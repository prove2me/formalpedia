-- Prove2me | solution 1 for GlobalTheory.ClassLatticeSelfDual.eq_globLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T17:07:42.962286+00:00
-- url     : https://prove2.me/submissions/b294bc55-5ca0-443c-9a33-b63955f3a836

import Mathlib
import Definitions.hex_51.hex_4d.Def_Formalism_LocalToGlobal_HermitianForms_FormsTied
import Definitions.hex_a5.hex_44.Def_Formalism_LocalToGlobal_Columns_TiedValLatG
import Definitions.hex_97.hex_c1.Def_Formalism_LocalToGlobal_Columns_TiedValNorm
import Definitions.hex_73.hex_9a.Def_Formalism_LocalToGlobal_Columns_TiedValRat
import Definitions.hex_9d.hex_91.Def_Formalism_LocalToGlobal_Columns_CoefModAt
import Definitions.hex_c4.hex_da.Def_Formalism_LocalRingCardinality_PosOfIsomEmb
import Definitions.hex_ba.hex_ac.Def_Formalism_QuotientMetricDivisors_ReductionLemmaZero
import Definitions.hex_fd.hex_0b.Def_Formalism_QuotientMetricDivisors_FinalW
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_9d.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SlopeStepG
import Definitions.hex_a3.hex_66.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HtPsiLeIffExists
import Definitions.hex_60.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualProperties
import Definitions.hex_b9.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ClassLatticeSelfDual
import Theorems.hex_e0.hex_35.Thm_GlobalTheory_ClassLatticeSelfDual_mem_span_of_mem_latS
import Theorems.hex_48.hex_06.Thm_Formalism_UG_P_csGlob_lattice
import Theorems.hex_d7.hex_5d.Thm_Formalism_UG_P_global_lattice_one_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Forms
open scoped Matrix ComplexOrder
open GlobalTheory GlobalTheory.ClassLatticeSelfDual
open Formalism.UG Formalism.UG.P
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {n : Type} [Fintype n] [DecidableEq n]
namespace GlobalTheory.ClassLatticeSelfDual
theorem _root_.solution (Λ L : Submodule (𝓞 E) (n → E)) (hfin : Module.Finite (𝓞 E) Λ)
    (hspan : Submodule.span E (Λ : Set (n → E)) = ⊤) (hL : Module.Finite (𝓞 E) L)
    (g : GL n (E ⊗[F] FiniteAdeleRing (𝓞 F) F))
    (h : ∀ x : n → E ⊗[F] FiniteAdeleRing (𝓞 F) F,
      x ∈ latS (F := F) (FiniteAdeleRing (𝓞 F) F)
        (tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F)) L ↔
      (g⁻¹).1 *ᵥ x ∈ latS (F := F) (FiniteAdeleRing (𝓞 F) F)
        (tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F)) Λ) :
    L = CS.globLat g Λ := by
  have : Nontrivial (FiniteAdeleRing (𝓞 F) F) := by
    obtain ⟨p, hp⟩ := Ideal.exists_maximal (𝓞 F)
    let v : HeightOneSpectrum (𝓞 F) :=
      ⟨p, hp.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hp (RingOfIntegers.not_isField F)⟩
    refine ⟨0, 1, fun h => ?_⟩
    have h1 : (0 : FiniteAdeleRing (𝓞 F) F) v = (1 : FiniteAdeleRing (𝓞 F) F) v := by rw [h]
    exact (zero_ne_one : (0 : v.adicCompletion F) ≠ 1) h1
  have hG := csGlob_lattice (F := F) Λ hfin hspan g
  have hLs : Submodule.span E (L : Set (n → E)) = ⊤ := by
    rw [eq_top_iff, ← hG.span_eq_top, Submodule.span_le]
    intro x hx
    exact mem_span_of_mem_latS (F := F) _ _ L x ((h _).2 hx)
  ext x
  conv_lhs => rw [← global_lattice_one_holds F E n L hL hLs]
  refine Iff.trans ?_ (h _)
  show ((1⁻¹ : GL n (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) : Matrix n n _) *ᵥ
      (fun i => inclE (F := F) (FiniteAdeleRing (𝓞 F) F) (x i)) ∈
      latS (F := F) (FiniteAdeleRing (𝓞 F) F)
        (tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F)) L ↔ _
  rw [inv_one, Units.val_one, Matrix.one_mulVec]
end GlobalTheory.ClassLatticeSelfDual
