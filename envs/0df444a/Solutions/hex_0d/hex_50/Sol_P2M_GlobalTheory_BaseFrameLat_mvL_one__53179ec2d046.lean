-- Prove2me | solution 1 for P2M_GlobalTheory_BaseFrameLat_mvL_one__53179ec2d046
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T05:32:19.885907+00:00
-- url     : https://prove2.me/submissions/b6e770b6-8ca8-4bf6-8069-159cca64f44b

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_6d.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_IntegralGLSuccEmbeddingMemParahoricTimesPrincipa
import Definitions.hex_74.hex_96.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TransportedFrameStandardLocalEqLocalizationStatement
import Definitions.hex_19.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicPointLatticeMulRationalGLStatement
import Definitions.hex_78.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalisationEqStdAtOfCongruentOneAtPrimeStatement
import Definitions.hex_cf.hex_24.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CompanionLatticeAdelicLatticeLocalizationEqStatement
import Definitions.hex_b5.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CompanionHermitianLatticeFgStatement
import Definitions.hex_0f.hex_28.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartBaseFrameBadPrimeEqCompanionLattice
import Theorems.hex_cb.hex_f0.Thm_Formalism_MainNotions_G_KAat_toLE_apply
import Theorems.hex_8b.hex_dc.Thm_GlobalTheory_AnalyticHom_val_one
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_38.hex_4a.Thm_GlobalTheory_ZH_RatModel_val_one
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.Bst.map_id



set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.UG Formalism.L2.Col Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat Formalism.L2.Forms Formalism.L2.Ker Formalism.MainNotions Formalism.L2.DIV Formalism.MainNotions.G GlobalTheory.TwU GlobalTheory.TwV
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.BaseFrameLat
namespace GlobalTheory.BaseFrameLat
theorem _root_.solution {E : Type} [Field E] [NumberField E] [StarRing E] {N : ℕ} (Λ : Submodule (𝓞 E) (Fin N → E)) : mvL 1 Λ = Λ := by
  unfold mvL
  convert Submodule.map_id _
  refine LinearMap.ext fun z => ?_
  show toLE 1 z = z
  rw [toLE_apply, Units.val_one, Matrix.one_mulVec]
end GlobalTheory.BaseFrameLat
