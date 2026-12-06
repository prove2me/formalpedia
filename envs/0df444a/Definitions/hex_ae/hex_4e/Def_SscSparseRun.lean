-- Prove2me | Definitions.hex_ae.hex_4e.Def_SscSparseRun
-- name    : SscSparseRun
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:30:09.257815+00:00
-- url     : https://prove2.me/theorems/ae4e04fb-a717-536a-aa12-8b995c8c026f
-- title:
--   Cost of processing sparse instances
-- statement:
--   Bound the enumeration and reconstruction work separately from the callbacks.

import Definitions.hex_ae.hex_08.Def_SscSparseFold

namespace Ssc.SparseFold

open D1 WordCode WordFunction WordRecords Resources SetMask TapeTask

theorem processRun (P V : TapeTask.Program) (d v : ℕ) (alu : BinaryMagnitude.Sound) : ∃e,∀{m B fee cost : ℕ}
    (ctx env a value : List Bool) (F : Family m) (ell q : ℕ) (X : Finset (Fin m)),2≤B → ctx.length≤B → env.length≤B →
    a.length≤B → value.length≤B → m≤B → ell≤B → q≤B → 0<fee → 0<cost →
    Downward F → (∅:Finset (Fin m))∈F → CursorTask.Oracle P d B fee ctx F ell →
    let G := small F ell
    let C := Shrink.output G q X
    let cfg := shared (ShrinkTask.cfg ctx ell q) env
    Executes V v B cost (threeWords env (write C) a) (threeWords env (write C) value) →
    Executes (process P V alu) e B (G.card*fee+cost) (threeWords cfg (write X) a) (threeWords cfg (write X) value) := by
  obtain ⟨h,shrink⟩ := ShrinkTask.run P d alu
  obtain ⟨u,find⟩ := invokeRun enterCode foundCode (ShrinkTask.program P alu) h
  obtain ⟨b,visit⟩ := invokeRun sendCode recvCode V v
  obtain ⟨e,pair⟩ := sequenceRun (invoke enterCode foundCode (ShrinkTask.program P alu)) (invoke sendCode recvCode V) u b
  refine ⟨12*e,?_⟩
  intro m B fee cost ctx env a value F ell q X big ctxSpace envSpace aSpace valSpace hm he hq pos costPos down zero oracle G C cfg paid
  let c := ShrinkTask.cfg ctx ell q
  let H := B^12
  have cap := (ShrinkTask.capacity B big).1
  change 48*(B+1)≤H at cap
  have wide : B≤H := by omega
  have high := big.trans wide
  have mask (T : Finset (Fin m)) : (write T).length=m := by simp [write]
  have ctrl : c.length≤7*B+3 := by simp only [c,ShrinkTask.cfg,CursorTask.config,DirectoryBudget.frameLength,lengthNat]; omega
  have sharedSize : cfg.length≤H := by change (framed c env).length≤_; rw [DirectoryBudget.frameLength]; omega
  have origin : Fits (threeWords cfg (write X) a) H := FamilyFold.rawFit _ _ _ sharedSize ((mask _).le.trans (by omega)) (by omega)
  have old : (memo env (write X) a).length≤5*B+2 := by simp only [memo,DirectoryBudget.frameLength,mask]; omega
  have startFit (T : Finset (Fin m)) := FamilyFold.rawFit c (write T) [] (show c.length≤H by omega)
    ((mask T).le.trans (show m≤H by omega)) (Nat.zero_le H)
  have joined : (framed c (memo env (write X) a)).length≤H := by rw [DirectoryBudget.frameLength]; omega
  have active : 0<G.card*fee := Nat.mul_pos (Finset.card_pos.mpr ⟨∅,Finset.mem_filter.mpr ⟨zero,by simp⟩⟩) pos
  have child := liftBase (shrink ctx F ell q X big ctxSpace hm he hq pos down zero oracle) wide
  have first := find (threeWords cfg (write X) a) _ _ (memo env (write X) a) high active origin (startFit X) (startFit C)
    (fitsWrapped _ _ (startFit X) joined) (fitsWrapped _ _ (startFit C) joined) (by omega) (enterValue c env (write X) a) child
  rw [foundValue] at first
  have mFit : Fits (mid c env (write X) (write C) a) H := FamilyFold.rawFit _ _ _
    (by simp only [DirectoryBudget.frameLength,mask]; omega) ((mask C).le.trans (by omega)) (by omega)
  have vFit (x : List Bool) (hx : x.length≤B) := FamilyFold.rawFit env (write C) x
    (envSpace.trans wide) ((mask C).le.trans (hm.trans wide)) (hx.trans wide)
  have keepLen : (framed c (write X)).length≤H := by rw [DirectoryBudget.frameLength,mask]; omega
  have vTotal : (framed env (framed c (write X))).length≤H := by simp only [DirectoryBudget.frameLength,mask]; omega
  have second := visit _ _ _ (framed c (write X)) high costPos mFit (vFit a aSpace) (vFit value valSpace)
    (fitsWrapped _ _ (vFit a aSpace) vTotal) (fitsWrapped _ _ (vFit value valSpace) vTotal)
    keepLen (sent c env (write X) (write C) a) (liftBase paid wide)
  rw [received] at second
  exact rescale (e:=12) (pair high origin mFit first second)

theorem run (P V : TapeTask.Program) (d v : ℕ) (alu : BinaryMagnitude.Sound) : ∃e,∀{m B fee cost : ℕ}
    (ctx env seed : List Bool) (F : Family m) (ell q : ℕ) (update : FamilyFold.Update m) (valid : List Bool→Prop),
    2≤B → ctx.length≤B → env.length≤B → m≤B → ell≤B → q≤B → 0<fee → 0<cost →
    Downward F → (∅:Finset (Fin m))∈F → valid seed → (∀a,valid a → a.length≤B) →
    CursorTask.Oracle P d B fee ctx F ell →
    let G := small F ell
    (∀X∈G,∀a,valid a →
      let C := Shrink.output G q X
      valid (update a C) ∧ Executes V v B cost (threeWords env (write C) a) (threeWords env (write C) (update a C))) →
    let cf := FamilyFold.layout (CursorTask.config ctx ell) (shared (ShrinkTask.cfg ctx ell q) env)
    let ls := (FamilyCursor.stream G).map (Shrink.output G q)
    Executes (program P V alu) e B (G.card^2*fee+G.card*cost) (threeWords cf (write (∅:Finset (Fin m))) seed)
      (threeWords cf [] (ls.foldl update seed)) ∧ valid (ls.foldl update seed) := by
  obtain ⟨hd,inside⟩ := processRun P V d v alu
  obtain ⟨e,all_⟩ := FamilyFold.run P (process P V alu) d hd
  refine ⟨12*(e+1),?_⟩
  intro m B fee cost ctx env seed F ell q update valid big ctxFits envFits hm he hq pos costPos down zero good sizes oracle G visitor cf ls
  let H := B^12
  have cap := (ShrinkTask.capacity B big).1
  change 48*(B+1)≤H at cap
  have wide : B≤H := by omega
  have bigH := big.trans wide
  let ectx := shared (ShrinkTask.cfg ctx ell q) env
  have fits : ectx.length≤H := by
    simp only [ectx,shared,ShrinkTask.cfg,CursorTask.config,DirectoryBudget.frameLength,lengthNat]; omega
  let f := fun a X=>update a (Shrink.output G q X)
  have op (X : Finset (Fin m)) (mem : X∈G) (a : List Bool) (h : valid a) :
      valid (f a X) ∧ Executes (process P V alu) hd H (G.card*fee+cost)
        (threeWords ectx (write X) a) (threeWords ectx (write X) (f a X)) := by
    obtain ⟨kept,runV⟩ := visitor X mem a h
    exact ⟨kept,liftBase (inside ctx env a (f a X) F ell q X big ctxFits envFits (sizes a h) (sizes _ kept)
      hm he hq pos costPos down zero oracle runV) wide⟩
  have call : CursorTask.Oracle P d H fee ctx F ell := fun T ht=>liftBase (oracle T ht) wide
  have loops := all_ ctx ectx seed F ell f valid bigH (ctxFits.trans wide) fits (hm.trans wide) (he.trans wide) pos
    (show 0<G.card*fee+cost by omega) down zero good (fun a h=>(sizes a h).trans wide) call op
  have ref : ls.foldl update seed=(FamilyCursor.stream G).foldl f seed := List.foldl_map ..
  change Executes (program P V alu) e H (G.card*(G.card*fee+cost+fee)) (threeWords cf (write (∅:Finset (Fin m))) seed) (threeWords cf [] ((FamilyCursor.stream G).foldl f seed)) ∧ valid ((FamilyCursor.stream G).foldl f seed) at loops
  rw [←ref] at loops
  refine ⟨?_,loops.2⟩
  apply rescale (e:=12)
  apply charge loops.1 (by omega)
  rw [pow_one]
  have active : 1≤G.card := Finset.card_pos.mpr ⟨∅,Finset.mem_filter.mpr ⟨zero,by simp⟩⟩
  have units : G.card*fee≤G.card^2*fee := Nat.mul_le_mul_right _ (by rw [pow_two]; exact Nat.le_mul_of_pos_right _ active)
  have raised := Nat.mul_le_mul_right (G.card^2*fee+G.card*cost) bigH
  simp only [Nat.mul_add] at raised ⊢
  rw [←Nat.mul_assoc G.card G.card fee,←pow_two]
  omega

end Ssc.SparseFold


