-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.IndEq.perO_gmap
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:58:04.383984+00:00
-- url     : https://prove2.me/submissions/b5cd3b9e-0df9-4478-80e8-4437b4e9e99c

import Mathlib
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_a4.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinAlgOfFinite
import Definitions.hex_75.hex_38.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ThetaMovedCosetIndicatorVacuumShape
import Definitions.hex_a1.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsLiftHalfLatticeRational
import Definitions.hex_d7.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GmapToAddSubgroup
import Theorems.hex_cd.hex_f3.Thm_GlobalTheory_Mem_Col2_IndEq_conjH_mem_homO
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT GlobalTheory.Mem.Col2.JetEx GlobalTheory.MomT.ThShape
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.IndEq
variable {E : Type} [Field E] [NumberField E] {W : Type} [AddCommGroup W] [Module E W] [Module (𝓞 E) W] [IsScalarTower (𝓞 E) E W]
variable {a b : ℕ} (γ : Sp E a ≃ₗ[E] Sp E a) (γ' : Sp E b ≃ₗ[E] Sp E b)
theorem solution (AA : Submodule (𝓞 E) E) (N : Submodule (𝓞 E) (Sp E a)) (N' : Submodule (𝓞 E) (Sp E b)) :
    perO AA (gmap γ N) (gmap γ' N') = gmap (conjH γ γ') (perO AA N N') := by
  refine Eq.trans ?_ (Submodule.map_span _ _).symm
  rw [perO]
  congr 1
  ext z
  constructor
  · rintro ⟨r, hr, y, hy, rfl⟩
    obtain ⟨x, rfl⟩ := (conjH γ γ').surjective y
    exact ⟨r • x, ⟨r, hr, x, (conjH_mem_homO γ γ' N N' x).1 hy, rfl⟩, map_smul (conjH γ γ') r x⟩
  · rintro ⟨_, ⟨r, hr, x, hx, rfl⟩, rfl⟩
    exact ⟨r, hr, conjH γ γ' x, (conjH_mem_homO γ γ' N N' x).2 hx, map_smul (conjH γ γ') r x⟩
