-- Prove2me | solution 1 for ProcureAssort.Hotelling.Supplement.lemma_L_3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T18:14:28.469472+00:00
-- url     : https://prove2.me/submissions/870dc82b-881b-47b0-9c7e-9fae2da00636

import Definitions.hex_86.hex_b9.Def_ProcureAssort_Hotelling_Supplement_CommonHotelling
import Theorems.hex_3b.hex_bc.Thm_ProcureAssort_Hotelling_Supplement_theorem_H_1
namespace ProcureAssort.Hotelling.Supplement

theorem _root_.solution (n : ℕ) (hn : 2 ≤ n) (S : Finset ℝ) (f : ℝ → ℝ)
    (hTypes : ValidTypes (fun _ : Fin n => S) (fun _ => f))
    (hReg : Regular (fun _ : Fin n => S) (fun _ => f)) (delta : ℝ) (hdelta : 0 < delta)
    (hRange : commonRange (n := n) S f ⟨0,by omega⟩ ≥ delta / (n-1 : ℕ)) :
    optDecLin (fun _ : Fin n => S) (fun _ => f) (hotGCS (equiLoc n) delta) (simplex n) =
      optCent (fun _ : Fin n => S) (fun _ => f) (hotGCS (equiLoc n) delta) (simplex n) ∧
    ValuesWellDefined (fun _ : Fin n => S) (fun _ => f) (hotGCS (equiLoc n) delta) := by
  first
  | exact ⟨((ProcureAssort.Hotelling.Supplement.theorem_H_1 n hn S f hTypes hReg delta hdelta)).1, ((ProcureAssort.Hotelling.Supplement.theorem_H_1 n hn S f hTypes hReg delta hdelta)).2⟩
  | (intros; exact ⟨((ProcureAssort.Hotelling.Supplement.theorem_H_1 n hn S f hTypes hReg delta hdelta)).1, ((ProcureAssort.Hotelling.Supplement.theorem_H_1 n hn S f hTypes hReg delta hdelta)).2⟩)
  | (apply ProcureAssort.Hotelling.Supplement.theorem_H_1 <;> first | assumption | infer_instance)

end ProcureAssort.Hotelling.Supplement
