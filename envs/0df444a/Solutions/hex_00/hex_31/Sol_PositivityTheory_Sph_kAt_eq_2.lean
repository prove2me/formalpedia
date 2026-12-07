-- Prove2me | solution 2 for PositivityTheory.Sph.kAt_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:53:56.65185+00:00
-- url     : https://prove2.me/submissions/bc951a6e-b680-442d-aafb-3bf758794e9f

import Definitions.hex_d0.hex_0f.Def_Development_WeilBound_ThetaLifts_SphericalLattices_HoweInert
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_df.hex_44.Def_Development_WeilBound_ThetaLifts_SphericalLattices_HoweDefs
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Sph
open scoped Matrix
open NumberField IsDedekindDomain Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes PositivityTheory.ThK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ}
theorem solution (X : Spc F E n) (v : Pl F) : KAt σ X v = GlobalTheory.InertSph.KAt σ X v := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
