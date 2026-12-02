-- Prove2me | solution 1 for GlobalTheory.EtC.MuTw.etaS_lift_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T14:11:20.523314+00:00
-- url     : https://prove2.me/submissions/64936716-8996-44d6-943c-5d127ac7fb01

import Mathlib
import Definitions.hex_54.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MuValInjective
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_ed.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPrimitiveRootAndRootsOfUnityStatement
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRulesStatement
import Definitions.hex_7e.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistOneToRootsOfUnitySectionsInjectiveStatement
import Definitions.hex_97.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistOneToRootsOfUnitySectionsSurjective
import Theorems.hex_a6.hex_f8.Thm_GlobalTheory_EtC_MuTw_etaS_sec
import Theorems.hex_8f.hex_d0.Thm_GlobalTheory_EtC_MuTw_eta_mk
import Theorems.hex_fd.hex_d6.Thm_GlobalTheory_EtC_MuTw_muVal_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC GlobalTheory.EtC.MuTw
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.MuTw
namespace GlobalTheory.EtC.MuTw
theorem _root_.solution (q : ℕ) [NeZero q] (V : Scheme.{0}) (ζ : Prim q Γ(V, ⊤)) (z : Sec (muS q) V) (a : ℕ)
    (h : muVal q z = ζ.1 ^ a) :
    Sec.map (etaS q) (ofRings.sec (twF q 1) V
      (Submodule.Quotient.mk (Finsupp.single ζ (ULift.up (a : ZMod q))))) = z := by
  refine (etaS_sec q V _).trans ((eta_mk q Γ(V, ⊤) ζ _).trans ?_)
  apply muVal_injective q V
  rw [h]
  change (((Additive.toMul (((a : ZMod q)) • Additive.ofMul (root q ζ)) : rootsOfUnity q Γ(V, ⊤)) :
    Γ(V, ⊤)ˣ) : Γ(V, ⊤)) = _
  rw [smul_eq, toMul_nsmul, toMul_ofMul, root_pow_coe, ZMod.val_natCast]
  exact (pow_eq_pow_mod a (prim_pow q ζ)).symm
end GlobalTheory.EtC.MuTw
