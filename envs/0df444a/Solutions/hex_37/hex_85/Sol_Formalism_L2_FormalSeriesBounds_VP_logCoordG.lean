-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.VP.logCoordG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:34:05.749057+00:00
-- url     : https://prove2.me/submissions/bcece58e-b8b2-450d-b9a7-ca797168ff59

import Definitions.hex_ac.hex_2f.Def_Formalism_LocalToGlobal_CharacterGerms_ValuationEqPairOfUnitGerm
import Definitions.hex_38.hex_6f.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieValG
import Theorems.hex_a5.hex_8b.Thm_Formalism_L2_FormalSeriesBounds_VP_cc_linPt
import Theorems.hex_6b.hex_68.Thm_Formalism_L2_FormalSeriesBounds_VP_jet_listG
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_57.hex_81.Thm_Formalism_IncomingBounds_tpjet_jetAt0_sum
import Theorems.hex_6b.hex_98.Thm_Formalism_L2_FormalSeriesBounds_VP_cc_subst_eq
import Theorems.hex_9c.hex_f3.Thm_Formalism_L2_FormalSeriesBounds_jet_C
import Theorems.hex_b7.hex_46.Thm_Formalism_L2_FormalSeriesBounds_jet_mul_C


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
open Formalism.L2.FormalSeriesBounds.VP
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
  {Var : Type} [Fintype Var] {n : ℕ}
variable (Y : FBChart C V O dd) (M : Var → Fin n × Fin dd → C)
namespace Formalism.L2.FormalSeriesBounds.VP
theorem _root_.solution {ι : Type} [Fintype ι] (cp : ι → Fin n) (uv : ι → Fin dd → C) (P : MvPolynomial ι C)
    (co : ι → Var → C)
    (hco : ∀ ℓ ∈ P.vars, ∀ b i, ∑ x, co ℓ x * M x (b, i) = if b = cp ℓ then uv ℓ i else 0) (F : PS C n dd) :
    MvPowerSeries.constantCoeff (DpolyN (Y.B.FK C) cp uv P F) =
      jetAt0 (MvPolynomial.aeval (fun ℓ => ∑ x, MvPolynomial.C (co ℓ x) * MvPolynomial.X x) P) (linPull Y M F) := by
  have hj1 : ∀ G : MvPowerSeries Var C, jetAt0 (1 : MvPolynomial Var C) G = MvPowerSeries.constantCoeff G :=
    fun G => by simpa using jet_C (σ := Var) (1 : C) G
  have hD : ∀ m ∈ P.support, MvPowerSeries.constantCoeff (DmonN (Y.B.FK C) cp uv m F) =
      jetAt0 (∏ ℓ, (∑ x, MvPolynomial.C (co ℓ x) * MvPolynomial.X x) ^ m ℓ) (linPull Y M F) := by
    intro m hm
    have h1 := jet_listG Y M cp uv co m F (Finset.univ : Finset ι).toList
      (fun ℓ _ hmℓ => hco ℓ ((MvPolynomial.mem_vars ℓ).2 ⟨m, hm, Finsupp.mem_support_iff.2 hmℓ⟩)) 1
    rw [one_mul, Finset.prod_map_toList, hj1, linPull, VP.cc_subst_eq (cc_linPt Y M)] at h1
    exact h1
  unfold DpolyN
  conv_rhs => rw [MvPolynomial.as_sum P]
  simp only [map_sum]
  rw [tpjet_jetAt0_sum]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  rw [MvPolynomial.aeval_monomial, map_mul, MvPowerSeries.constantCoeff_C, hD m hm, MvPolynomial.algebraMap_eq,
    mul_comm (MvPolynomial.C (MvPolynomial.coeff m P)), jet_mul_C, Finsupp.prod_fintype _ _ (fun ℓ => pow_zero _)]
end Formalism.L2.FormalSeriesBounds.VP
