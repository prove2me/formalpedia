-- Prove2me | Definitions.hex_3b.hex_1a.Def_SscFamilyFoldRun
-- name    : SscFamilyFoldRun
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:27:48.203772+00:00
-- url     : https://prove2.me/theorems/3b1a8b89-05ac-5c44-808b-8777c171bdd9
-- title:
--   Transition count of streaming enumeration
-- statement:
--   Charge the membership query and callback costs once per visited small member.

import Definitions.hex_c6.hex_25.Def_SscFamilyFoldRound
import Definitions.hex_f8.hex_de.Def_SscFamilyTrail

namespace Ssc.FamilyFold

open D1 WordCode WordFunction WordRecords Resources SetMask TapeTask

abbrev Update (m : ℕ) := List Bool→Finset (Fin m)→List Bool

theorem visits {m B d fee : ℕ} (P : Program) (cfg : List Bool) (G : Family m) (down : Downward G)
    (change_ : Update m) (valid : List Bool→Prop)
    (validUpdate : ∀S∈G,∀a,valid a → valid (change_ a S))
    {S : Finset (Fin m)} {more : List (Finset (Fin m))} (path : FamilyCursor.Trail G S more)
    (alwaysStep : ∀(T : Finset (Fin m)),T∈G → ∀a,valid a →
      let r := FamilyCursor.next G T
      Executes P d B fee (frame cfg (write T) a [true]) (frame cfg (nextMask r) (change_ a T) (nextFlag r)))
    (member : S∈G) (a : List Bool) (ok : valid a) :
    Walk P d B (frame cfg (write S) a [true]) (frame cfg [] ((S::more).foldl change_ a) [])
      ((more.length+1)*fee) ∧ valid ((S::more).foldl change_ a) := by
  induction path generalizing a with
  | @end_ S h =>
    have one := alwaysStep S member a ok
    rw [h] at one
    exact ⟨by simpa only [List.length_nil,Nat.zero_add,Nat.one_mul,nextMask,nextFlag,List.foldl_cons,List.foldl_nil] using Walk.last one rfl,
      validUpdate S member a ok⟩
  | @later S R more hit path ih =>
    have one := alwaysStep S member a ok
    rw [hit] at one
    have s := FamilyCursor.nextSpec G down S
    rw [hit] at s
    obtain ⟨rest,good⟩ := ih s.1 _ (validUpdate S member a ok)
    have full := Walk.next one (by decide : ([true]:List Bool)≠[]) rest
    exact ⟨by simpa only [List.foldl_cons,List.length_cons,Nat.succ_mul,Nat.add_comm fee] using full,good⟩

/-- Stream all small members in colex order through a caller-supplied state update. -/
theorem run (P V : Program) (o v : ℕ) : ∃e,∀{m B search cost : ℕ}
    (ctx env seed : List Bool) (F : Family m) (ell : ℕ) (change_ : Update m) (valid : List Bool→Prop),
    2≤B → ctx.length≤B → env.length≤B → m≤B → ell≤B → 0<search → 0<cost →
    Downward F → (∅:Finset (Fin m))∈F → valid seed → (∀a,valid a → a.length≤B) →
    CursorTask.Oracle P o B search ctx F ell →
    (∀S∈small F ell,∀a,valid a → valid (change_ a S) ∧
      Executes V v B cost (threeWords env (write S) a) (threeWords env (write S) (change_ a S))) →
    let cfg := layout (CursorTask.config ctx ell) env
    let G := small F ell
    let out := (FamilyCursor.stream G).foldl change_ seed
    Executes (program P V) e B (G.card*(cost+search)) (threeWords cfg (write (∅:Finset (Fin m))) seed)
      (threeWords cfg [] out) ∧ valid out := by
  obtain ⟨d,next⟩ := round P V o v
  obtain ⟨u,start⟩ := transformRun firstCode
  obtain ⟨w,finish⟩ := transformRun endCode
  obtain ⟨b,coda⟩ := sequenceRun (loop (body P V)) (transform endCode) (d+1) w
  obtain ⟨e,whole⟩ := sequenceRun (transform firstCode) (sequence (loop (body P V)) (transform endCode)) u b
  refine ⟨6*(e+2),?_⟩
  intro m B search cost ctx env seed F ell change_ valid big ctxFit envFit hm he searchPos costPos down zero ok fits oracle visitor cfg G out
  have init : (∅:Finset (Fin m))∈G := Finset.mem_filter.mpr ⟨zero,by simp⟩
  have downG : Downward G := FamilyCursor.smallDown F ell down
  let L := FamilyCursor.tailStream G (FamilyCursor.above G ∅).card ∅
  have enum : FamilyCursor.stream G=∅::L := if_pos init
  have num := (FamilyCursor.allMembers G downG).2.2
  rw [enum,List.length_cons] at num
  have keep (S : Finset (Fin m)) (hs : S∈G) (a : List Bool) (h : valid a) := (visitor S hs a h).1
  have step (S : Finset (Fin m)) (hs : S∈G) (a : List Bool) (h : valid a) :=
    next ctx env a (change_ a S) F ell S big ctxFit envFit (fits _ h) (fits _ (keep S hs a h)) hm he searchPos costPos
      oracle (visitor S hs a h).2
  have path := FamilyCursor.follows G downG (FamilyCursor.above G ∅).card ∅ rfl
  obtain ⟨walk,good⟩ := visits (body P V) cfg G downG change_ valid
    keep path step init seed ok
  have finishVal : ((∅:Finset (Fin m))::L).foldl change_ seed=out := by change _=(FamilyCursor.stream G).foldl _ _; rw [enum]
  change Walk _ _ _ _ (frame cfg [] (((∅:Finset (Fin m))::L).foldl change_ seed) []) ((L.length+1)*(cost+search)) at walk
  rw [finishVal,num] at walk
  change valid (((∅:Finset (Fin m))::L).foldl change_ seed) at good
  rw [finishVal] at good
  refine ⟨?_,good⟩
  let H := B^6
  have cap : 16*(B+1)≤H := CursorTask.roomy B big
  have large : B≤H := by omega
  have hH := big.trans large
  have cfgSize : cfg.length≤7*B+3 := by
    change (framed (framed ctx (natWord ell)) env).length≤_; simp only [DirectoryBudget.frameLength,lengthNat]; omega
  have sm : (write (∅:Finset (Fin m))).length=m := by simp [write]
  have seedSize := fits seed ok
  have endSize := fits out good
  have startFit : Fits (threeWords cfg (write (∅:Finset (Fin m))) seed) H := rawFit _ _ _ (by omega) (by omega) (by omega)
  have midFit : Fits (frame cfg (write (∅:Finset (Fin m))) seed [true]) H :=
    frameFit (by omega) (by omega) (by change 1≤H; omega)
  have endFit : Fits (frame cfg [] out []) H := frameFit (by omega) (by simp; omega) (Nat.zero_le _)
  have joins := whole hH startFit midFit (start H _ hH startFit)
    (coda hH midFit endFit (liftBase (repeatRun big walk) large) (finish H _ hH endFit))
  rw [complete] at joins
  apply rescale (e:=6)
  apply charge joins (by omega)
  have positive := Nat.mul_pos (Finset.card_pos.mpr ⟨_,init⟩) (show 0<cost+search by omega)
  have scale := Nat.mul_le_mul_right (G.card*(cost+search)) ((by decide : 4≤2^2).trans (Nat.pow_le_pow_left hH 2))
  omega

end Ssc.FamilyFold


