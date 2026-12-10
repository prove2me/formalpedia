-- Prove2me | solution 1 for GlobalTheory.TwU.latCo_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T14:48:29.66259+00:00
-- url     : https://prove2.me/submissions/c3fc7abe-08ec-4fdc-8ac3-c224d3f4bb8f

import Mathlib
import Definitions.hex_42.hex_1c.Def_Formalism_LocalToGlobal_KernelLattices_TopPin
import Definitions.hex_36.hex_62.Def_Formalism_LocalToGlobal_KernelLattices_KerMtPin
import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_fd.hex_71.Def_Formalism_LocalToGlobal_HermitianColumns_HermCols
import Definitions.hex_d1.hex_bf.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_StepIn
import Definitions.hex_3e.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_ToLEInvApply
import Definitions.hex_df.hex_92.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwGen
import Definitions.hex_24.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NatCastMemOfPlace
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_50.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_MemMoveLevUloc
import Definitions.hex_31.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsMidLevIff
import Theorems.hex_37.hex_af.Thm_GlobalTheory_TwU_mvL_mul
import Theorems.hex_4f.hex_65.Thm_Formalism_MainNotions_G_KAat_compan_mvL
import Theorems.hex_fc.hex_89.Thm_Formalism_MainNotions_G_KAat_latAd_rat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TwU
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.UG Formalism.L2.Col Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat
open scoped TensorProduct
variable {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {N : ℕ}
variable {sp : Spaces R F E}
namespace GlobalTheory.TwU
theorem _root_.solution (J : Matrix (Fin N) (Fin N) E) (co γ : GL (Fin N) E) (hγ : γ ∈ UJ (sp.cm.sig : E →+* E) J) (a : 𝓞 E)
    (y : GL (Fin N) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) (Lb : Submodule (𝓞 E) (Fin N → E)) :
    latCo sp J co a (ratA F γ * y) Lb = mvL (co * γ * co⁻¹) (latCo sp J co a y Lb) := by
  unfold latCo
  rw [latAd_rat, compan_mvL J a γ hγ, ← mvL_mul, ← mvL_mul, inv_mul_cancel_right]
end GlobalTheory.TwU
