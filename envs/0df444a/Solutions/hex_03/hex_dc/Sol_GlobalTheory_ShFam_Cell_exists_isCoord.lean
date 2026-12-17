-- Prove2me | solution 1 for GlobalTheory.ShFam.Cell.exists_isCoord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T14:12:54.458677+00:00
-- url     : https://prove2.me/submissions/bdb395e4-ceaa-478d-a19a-ab114cfc49e6

import Mathlib
import Definitions.hex_76.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellOpenLe
import Definitions.hex_40.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellAtCoordEqInf
import Definitions.hex_31.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagComponentFramePermutation
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_4b.hex_e5.Thm_GlobalTheory_GenericFreeness_HasBasisAway_iSup
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_15.hex_87.Thm_GlobalTheory_ShFam_Cell_InCell_map
import Theorems.hex_f2.hex_8b.Thm_GlobalTheory_ShFam_Cell_cellAt_coord_eq_inf
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits NumberField TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Cell
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Z : Model Xo c β}
  {F : Type} [Field F] {e : F ≃+* c.F}
namespace GlobalTheory.ShFam.Cell
theorem _root_.solution (C : FlagCpt Z e) {V : (gen Z).Opens} (hV : IsAffineOpen V) {φV : c.F →+* Γ(gen Z, V)}
    (f₀ : EigFrame Z φV (hV.fromSpec ≫ genι Z)) (w : ∀ τ : E →+* ℂ, Equiv.Perm (Fin (Dw.mult τ))) :
    ∃ u : Coord Dw → Γ(C.Y.X, cellOpen C hV f₀ w), IsCoord C hV f₀ w u := by
  let X : Scheme := C.Y.X
  let ι := {q : Σ U : X.Opens, (∀ τ : E →+* ℂ, Above (Dw.mult τ) → Γ(X, U)) // CellAt C hV f₀ w q.1 q.2}
  let Ui : ι → X.Opens := fun i => i.1.1
  have hle : ∀ i : ι, Ui i ≤ cellOpen C hV f₀ w := fun i => le_sSup ⟨i.1.2, i.2⟩
  have hcov : cellOpen C hV f₀ w ≤ iSup Ui :=
    sSup_le fun U ⟨a, h⟩ => le_iSup Ui (⟨⟨U, a⟩, h⟩ : ι)
  have hglue : ∀ (τ : E →+* ℂ) (p : Above (Dw.mult τ)), ∃ s : Γ(X, cellOpen C hV f₀ w),
      ∀ i : ι, X.presheaf.map (homOfLE (hle i)).op s = i.1.2 τ p := fun τ p => by
    obtain ⟨s, hs, -⟩ := X.sheaf.existsUnique_gluing' Ui (cellOpen C hV f₀ w) (fun i => homOfLE (hle i)) hcov
      (fun i => i.1.2 τ p) (fun i j => cellAt_coord_eq_inf C hV f₀ w _ _ _ _ i.2 j.2 τ p)
    exact ⟨s, hs⟩
  choose u hu using hglue
  exact ⟨fun q => u q.1 q.2, fun U a h hle' τ p => hu τ p ⟨⟨U, a⟩, h⟩⟩
end GlobalTheory.ShFam.Cell
