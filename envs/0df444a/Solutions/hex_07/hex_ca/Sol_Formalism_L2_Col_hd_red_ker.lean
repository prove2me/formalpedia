-- Prove2me | solution 1 for Formalism.L2.Col.hd_red_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T17:07:14.037621+00:00
-- url     : https://prove2.me/submissions/27f18bf8-1081-44c0-86e6-46c7fa539271

import Definitions.hex_30.hex_59.Def_Formalism_LocalToGlobal_Columns_HermitianFormLastCoordinateUniformizerVectorSelf
import Definitions.hex_3b.hex_b5.Def_Formalism_LocalToGlobal_Columns_TiedLv
import Definitions.hex_64.hex_71.Def_Formalism_LocalToGlobal_Columns_TiedHDisc
import Theorems.hex_43.hex_81.Thm_Formalism_DivisionValues_ReductionFirst_cO_cO
import Theorems.hex_55.hex_c9.Thm_Formalism_DivisionValues_ValuationRepresentative_cO_cO
import Theorems.hex_23.hex_af.Thm_Formalism_L2_Col_BasePi_mem
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [StarRing E] {ST : Finset (Pl E)} {π : 𝓞 E} {T : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (hB : BasePi ST π) (hT : π * cO E π = (T : 𝓞 E)) :
    LinearMap.ker (hd_red ST) = Ideal.span {(T : 𝓞 E)} := by
  ext r
  rw [LinearMap.mem_ker, Ideal.mem_span_singleton, ← hT]
  constructor
  · intro h
    have h1 : ∀ P ∈ ST, r ∈ P.asIdeal := fun P hP =>
      (Submodule.Quotient.mk_eq_zero _).1 (congrFun (congrArg Prod.fst h) ⟨P, hP⟩)
    have h2 : ∀ P ∈ ST, cO E r ∈ P.asIdeal := fun P hP =>
      (mem_conjP P r).1 ((Submodule.Quotient.mk_eq_zero _).1 (congrFun (congrArg Prod.snd h) ⟨P, hP⟩))
    have d1 : π ∣ r := (hB.dvd r).1 h1
    have d2 : cO E π ∣ r := by
      obtain ⟨s, hs⟩ := (hB.dvd (cO E r)).1 h2
      refine ⟨cO E s, ?_⟩
      rw [← map_mul, ← hs, cO_cO]
    exact hB.cop.mul_dvd d1 d2
  · rintro ⟨s, rfl⟩
    refine Prod.ext (funext fun P => ?_) (funext fun P => ?_)
    · refine (Submodule.Quotient.mk_eq_zero _).2 ?_
      rw [mul_assoc]
      exact Ideal.mul_mem_right _ _ (hB.mem P.2)
    · refine (Submodule.Quotient.mk_eq_zero _).2 ((mem_conjP P.1 _).2 ?_)
      rw [map_mul, map_mul, cO_cO, mul_comm (cO E π), mul_assoc]
      exact Ideal.mul_mem_right _ _ (hB.mem P.2)
end Formalism.L2.Col
