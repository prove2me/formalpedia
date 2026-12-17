-- Prove2me | solution 1 for GlobalTheory.HoweEveryPlace.allInKer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T09:14:24.143556+00:00
-- url     : https://prove2.me/submissions/040c695b-cee6-4b4b-b247-45e657b999f3

import Mathlib
import Definitions.hex_30.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaEqB
import Definitions.hex_85.hex_91.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsThetaSubSelf
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_f3.hex_6b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityUnitary_04890ad4cb16f96d
import Definitions.hex_27.hex_c3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityReal_e92bbcc59ed05d18
import Definitions.hex_95.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HypothesesAbsDet_6833bb21ab80e2a5
import Definitions.hex_d0.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HoweDualityFiniteOfUnitary
import Definitions.hex_61.hex_55.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MatchedMapsGlobalSumStatement
import Definitions.hex_80.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MatchedMapsLocalSumStatement
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HoweDualityRealPlacesTrivialCharFockLiftStatement
import Definitions.hex_40.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MatchedMapsIntertwiningStatement
import Definitions.hex_52.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TripleGeometryUnitary
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_9a.hex_2d.Thm_GlobalTheory_T_howeDuality_realPlaces_trivialChar_fockLift
import Theorems.hex_38.hex_fc.Thm_GlobalTheory_T_howe_duality_finite_of_unitary
import Theorems.hex_a0.hex_31.Thm_GlobalTheory_T_matched_maps_global_sum
import Theorems.hex_57.hex_43.Thm_GlobalTheory_T_matched_maps_intertwining
import Theorems.hex_46.hex_0a.Thm_GlobalTheory_T_matched_maps_local_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.HoweEveryPlace
namespace GlobalTheory.HoweEveryPlace
theorem _root_.solution : GlobalTheory.Published.HoweDualityUnitary → GlobalTheory.Published.HoweDualityReal → GlobalTheory.Published.MinguezThetaGL → GlobalTheory.FunPr.Hypotheses₂ →
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (Bs : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Base F E) (a a' : ℕ) (G : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Geo σ a a') (Xc : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Chars F E)
    (om : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Rep σ G.V G.W) (om' : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Rep σ G.V' G.W), GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.IsTriple Bs G Xc om om' →
    ∀ (R : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.RealMaps F a a') (Rf : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.FinMaps F a a'),
    GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.IsMatched Bs G Xc om om' R Rf →
    ∀ N, GlobalTheory.CoinvKer.IsThetaSub om Bs.emb (GlobalTheory.SquareAgree.algD G.M Bs.ψ Bs.emb) N →
      N ≠ GlobalTheory.SquareAgree.algD G.M Bs.ψ Bs.emb →
      ∀ ΦD ∈ N, GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.PolMatch Bs G Xc R Rf ΦD 0 := by
  intro hU hR hMin hP F E _ _ _ _ _ σ Bs a a' G Xc om om' _ R Rf hM N hN hne
  refine GlobalTheory.T.matched_maps_intertwining hP F E σ Bs a a' G Xc om om' R Rf hM (fun v => ?_)
    (GlobalTheory.T.howeDuality_realPlaces_trivialChar_fockLift hR F E σ Bs a a' G Xc om om' R Rf hM) N hN hne
  rcases isEmpty_or_nonempty (E →ₐ[F] Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Fv F v) with h | h
  · exact GlobalTheory.T.matched_maps_global_sum (GlobalTheory.T.howe_duality_finite_of_unitary hP hU) F E σ Bs a a' G Xc om om' R Rf hM v h
  · exact GlobalTheory.T.matched_maps_local_sum hP hMin F E σ Bs a a' G Xc om om' R Rf hM v h
end GlobalTheory.HoweEveryPlace
