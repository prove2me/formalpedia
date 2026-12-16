-- Prove2me | solution 1 for GlobalTheory.RealMult.DetGen.smul_cancel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:13:30.678281+00:00
-- url     : https://prove2.me/submissions/b408a0a2-4147-457b-9279-75a7f432829a

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_40.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitObj
import Definitions.hex_9d.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsDPModel
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDetGen
import Definitions.hex_b2.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsModelValHomog
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_ec.hex_b6.Thm_GlobalTheory_RealMult_Obj_invertible_detOmega
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.RealMult
namespace GlobalTheory.RealMult
namespace DetGen
theorem _root_.solution {F : Type} [Field F] [NumberField F] {𝔠 : FracId F} {R : Type} [CommRing R]
    (X : Obj F 𝔠 (Sp R)) (δ : X.DetGen) {r s : R} (h : r • δ.1 = s • δ.1) : r = s := by
  haveI := Obj.invertible_detOmega X
  refine FaithfulSMul.eq_of_smul_eq_smul (α := X.DetOmega) fun m ↦ ?_
  have hm : m ∈ Submodule.span R {δ.1} := by rw [δ.2]; exact Submodule.mem_top
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hm
  rw [smul_comm r t, smul_comm s t, h]
end DetGen
end GlobalTheory.RealMult
