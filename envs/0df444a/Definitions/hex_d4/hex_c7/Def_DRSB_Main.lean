-- Prove2me | Definitions.hex_d4.hex_c7.Def_DRSB_Main
-- name    : DRSB_Main
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T10:12:55.569397+00:00
-- url     : https://prove2.me/theorems/d4c75714-c02a-5e0d-9e36-46b08a575e55
-- title:
--   Second-best value in closed form
-- statement:
--   $V^{SB}=U(v(0,X_0)-L_0)$ under $\delta^-T\le A_{\max}$.
--
--   Part of the Lean library proving the second-best value formula of Proposition 3.2.
-- source:
--   Aïd, Possamaï, Touzi, Optimal electricity demand response contracting with responsiveness incentives, arXiv:1810.09063v3, Proposition 3.2 (p. 11) and Appendix A.3 (pp. 28-31)

import Definitions.hex_50.hex_75.Def_DRSB_UpperMain
import Definitions.hex_d2.hex_f8.Def_DRSB_Lower
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace DemandResponse.SecondBest
namespace DRX
variable {N d : ℕ}
theorem lower (P : Params N d) (hcap : negp (delta P) * P.T ≤ P.Amax) :
    ((Uprod P (v0 P - L0 P) : ℝ) : EReal) ≤ VSB P := by
  have key : ∀ ε : ℝ, 0 < ε →
      ((-Real.exp (P.p * (L0 P - v0 P) + P.p * ε) : ℝ) : EReal) ≤ VSB P := by
    intro ε hε
    obtain ⟨n, z, g, h⟩ := lower_approx P hcap ε hε
    refine le_trans ?_ (lower_step P n z g)
    have hp := P.hp
    norm_cast
    simp only [neg_le_neg_iff, Real.exp_le_exp]
    unfold v0
    nlinarith
  have ht : Tendsto (fun ε : ℝ => ((-Real.exp (P.p * (L0 P - v0 P) + P.p * ε) : ℝ) : EReal))
      (𝓝[>] 0) (𝓝 ((Uprod P (v0 P - L0 P) : ℝ) : EReal)) := by
    have : Tendsto (fun ε : ℝ => (-Real.exp (P.p * (L0 P - v0 P) + P.p * ε) : ℝ))
        (𝓝[>] 0) (𝓝 (Uprod P (v0 P - L0 P))) := by
      have hc : Continuous (fun ε : ℝ => -Real.exp (P.p * (L0 P - v0 P) + P.p * ε)) := by
        fun_prop
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
      convert this using 2
      simp [Uprod]
      ring_nf
    exact (continuous_coe_real_ereal.tendsto _).comp this
  exact le_of_tendsto ht (eventually_nhdsWithin_of_forall fun ε hε => key ε hε)
theorem main (P : Params N d) (hcap : negp (delta P) * P.T ≤ P.Amax) :
    VSB P = ((Uprod P (v0 P - L0 P) : ℝ) : EReal) :=
  le_antisymm (upper P) (lower P hcap)
end DRX
end DemandResponse.SecondBest


