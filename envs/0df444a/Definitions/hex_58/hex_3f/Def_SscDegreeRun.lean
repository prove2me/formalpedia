-- Prove2me | Definitions.hex_58.hex_3f.Def_SscDegreeRun
-- name    : SscDegreeRun
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:28:15.918543+00:00
-- url     : https://prove2.me/theorems/583ff443-7d91-502b-947b-1cb8546f4b90
-- title:
--   Resource bounds for degree computation
-- statement:
--   Return the full degree table in polynomial space while charging each streamed member.

import Definitions.hex_ac.hex_1f.Def_SscDegreeScan
import Definitions.hex_3b.hex_1a.Def_SscFamilyFoldRun

namespace Ssc.DegreeScan

open D1 WordCode WordFunction WordRecords Resources SetMask TapeTask

noncomputable def compute (P : TapeTask.Program) (alu : BinaryMagnitude.Sound) :=
  FamilyFold.program P (transform (code alu))

theorem sizeLimit {m B : ℕ} (big : 2≤B) (small : m≤B) : m*(2*(m+1)+1)≤B^6 := by
  have t : 16≤B^4 := (by decide : 16≤2^4).trans (Nat.pow_le_pow_left big _)
  have wide := Nat.mul_le_mul_right B t
  have cap : 2*(m+1)+1≤B^5 := by rw [pow_succ]; omega
  calc
    _ ≤ B*B^5 := Nat.mul_le_mul small cap
    _ = _ := by rw [pow_succ B 5,Nat.mul_comm]

theorem run (P : TapeTask.Program) (d : ℕ) (alu : BinaryMagnitude.Sound) : ∃e,∀{m B fee : ℕ}
    (ctx : List Bool) (F : Family m) (ell : ℕ) (w : Shrink.Window m),
    2≤B → ctx.length≤B → m≤B → ell≤B → 0<fee → Downward F → (∅:Finset (Fin m))∈F →
    CursorTask.Oracle P d B fee ctx F ell →
    let cfg := FamilyFold.layout (CursorTask.config ctx ell) (env w)
    let G := small F ell
    Executes (compute P alu) e B (G.card*fee)
      (threeWords cfg (write (∅:Finset (Fin m))) (base m)) (threeWords cfg [] (table (Shrink.degree (Shrink.pool G w)))) := by
  obtain ⟨v,visit⟩ := transformRun (code alu)
  obtain ⟨e,scan⟩ := FamilyFold.run P (transform (code alu)) d v
  refine ⟨6*(e+1),?_⟩
  intro m B fee ctx F ell w big ctxSize hm hel positive down zero oracle cfg G
  let H := B^6
  have cap : 16*(B+1)≤H := CursorTask.roomy B big
  have wide : B≤H := by omega
  have bigH := big.trans wide
  have mask (T : Finset (Fin m)) : (write T).length=m := by simp [write]
  have envFits : (env w).length≤H := by rw [env,DirectoryBudget.frameLength,mask,mask]; omega
  let valid := fun a : List Bool=>∃g : Fin m→ℕ,a=table g
  let fn := fun acc (S : Finset (Fin m))=>advance (env w) acc (write S)
  have fits (a : List Bool) (ok : valid a) : a.length≤H := by
    obtain ⟨g,rfl⟩ := ok; exact (width g).trans (sizeLimit big hm)
  have callback (S : Finset (Fin m)) (_hs : S∈G) (a : List Bool) (h : valid a) :
      valid (fn a S) ∧ Executes (transform (code alu)) v H 1 (threeWords (env w) (write S) a)
        (threeWords (env w) (write S) (fn a S)) := by
    refine ⟨?_,visit H _ bigH (RecursiveDriver.fit3 envFits ((mask S).le.trans (by omega)) (fits a h))⟩
    obtain ⟨g,rfl⟩ := h
    exact ⟨bump w S g,update alu w g S⟩
  have guest : CursorTask.Oracle P d H fee ctx F ell := fun T size=>liftBase (oracle T size) wide
  have all_ := (scan ctx (env w) (base m) F ell fn valid bigH (ctxSize.trans wide) envFits (hm.trans wide) (hel.trans wide)
    positive (by decide : 0<1) down zero ⟨_,initial m⟩ fits guest callback).1
  have exact_ := totals alu w G (FamilyCursor.smallDown F ell down)
  change (FamilyCursor.stream G).foldl fn (base m)=_ at exact_
  rw [exact_] at all_
  apply rescale (e:=6)
  apply charge all_ (by omega)
  rw [pow_one]
  have h := Nat.mul_le_mul_right fee bigH
  have mul_ := Nat.mul_le_mul_left G.card (show 1+fee≤H*fee by omega)
  simpa only [Nat.mul_left_comm G.card H] using mul_

end Ssc.DegreeScan


