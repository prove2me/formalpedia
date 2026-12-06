-- Prove2me | solution 1 for GlobalTheory.VB.IsSmoothProjCurve.isPrincipalIdealRing_stalk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T19:45:51.579839+00:00
-- url     : https://prove2.me/submissions/805c1300-f6ba-45b7-b7ef-5fbeb9827dbb

import Mathlib
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_a8.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VectorBundleOfFreeStalksStatement
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
import Definitions.hex_be.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPrincipalIdealRingStalk
import Theorems.hex_82.hex_71.Thm_GlobalTheory_VB_IsProjCurve_isNoetherian
import Theorems.hex_53.hex_5f.Thm_GlobalTheory_VB_IsProperCurve_isNoetherian
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_forall_isDomain_and_isIntegrallyClosed_stalk_of_smooth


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
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB
open GlobalTheory.Twist (resM germ_resM)
open GlobalTheory GlobalTheory.VB
variable {X : Scheme.{0}} [IsIntegral X] {F : X.Modules}
namespace GlobalTheory.VB
namespace IsSmoothProjCurve
theorem _root_.solution {k : Type} [Field k] [Algebra k Γ(X, ⊤)]
    (hC : IsSmoothProjCurve k X) (x : X) : IsPrincipalIdealRing (X.presheaf.stalk x) := by
  have := hC.smooth
  have := hC.toIsProjCurve.isNoetherian
  have hn := (forall_isDomain_and_isIntegrallyClosed_stalk_of_smooth (strHom k X) (fun y => by
    have hf : IsField ((Sp k).presheaf.stalk y) := by
      have : Ring.KrullDimLE 0 ((Sp k).presheaf.stalk y) :=
        krullDimLE_of_coheight_le (by
          have : Subsingleton (Sp k) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
          exact (Order.coheight_eq_zero.2 (fun b _ => (Subsingleton.elim b y).le)).le)
      have : IsIntegral (Sp k) := inferInstanceAs (IsIntegral (Spec (.of k)))
      exact Ring.KrullDimLE.isField_of_isDomain
    letI := hf.toField
    exact ⟨inferInstance, inferInstance⟩) x).2
  have h1 : Ring.KrullDimLE 1 (X.presheaf.stalk x) := by
    refine krullDimLE_of_coheight_le ?_
    have e : topologicalKrullDim X = Order.krullDim X :=
      Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X))
    have := Order.coheight_le_krullDim x
    rw [← e, hC.dim_eq] at this
    exact_mod_cast this
  have h3 : IsIntegrallyClosed (X.presheaf.stalk x) ∧ ∀ P : Ideal (X.presheaf.stalk x),
      P ≠ ⊥ → P.IsPrime → P = IsLocalRing.maximalIdeal _ :=
    ⟨hn, fun P h0 hP => IsLocalRing.eq_maximalIdeal
      (Ring.krullDimLE_one_iff_of_noZeroDivisors.mp h1 P h0 hP)⟩
  exact ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain (X.presheaf.stalk x)).out 0 3).mpr h3
end IsSmoothProjCurve
end GlobalTheory.VB
