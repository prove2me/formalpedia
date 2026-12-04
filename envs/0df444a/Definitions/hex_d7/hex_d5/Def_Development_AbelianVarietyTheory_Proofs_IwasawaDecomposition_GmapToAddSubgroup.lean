-- Prove2me | Definitions.hex_d7.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GmapToAddSubgroup
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GmapToAddSubgroup
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T15:15:31.548733+00:00
-- url     : https://prove2.me/theorems/d7d5c52c-5e54-54d7-8bb2-6af1fb93110b
-- title:
--   Gmap To Add Subgroup
-- statement:
--   Definitions and structural lemmas for Gmap To Add Subgroup, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GmapToAddSubgroup.lean

import Mathlib
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_a4.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinAlgOfFinite
import Definitions.hex_75.hex_38.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ThetaMovedCosetIndicatorVacuumShape
import Definitions.hex_a1.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsLiftHalfLatticeRational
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
namespace GlobalTheory.Mem.Col2.IndEq
section Lat
variable {E : Type} [Field E] [NumberField E] {W : Type} [AddCommGroup W] [Module E W] [Module (𝓞 E) W] [IsScalarTower (𝓞 E) E W]
variable {a b : ℕ} (γ : Sp E a ≃ₗ[E] Sp E a) (γ' : Sp E b ≃ₗ[E] Sp E b)
def conjH : HomE E a b ≃ₗ[E] HomE E a b := LinearEquiv.arrowCongr γ γ'
variable [StarRing E]
end Lat
section Pull
variable {X : Fields} (A : Amb X) {a b : ℕ}
end Pull
end GlobalTheory.Mem.Col2.IndEq
end


