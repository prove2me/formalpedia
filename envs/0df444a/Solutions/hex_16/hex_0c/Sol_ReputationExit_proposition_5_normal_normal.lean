-- Prove2me | solution 1 for ReputationExit.proposition_5_normal_normal
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:22:34.676744+00:00
-- url     : https://prove2.me/submissions/eacae1b0-e539-4849-bbf2-bb6331fb9055

import Theorems.hex_28.hex_33.Thm_ReputationExit_assumption_3_normal_normal
import Theorems.hex_ef.hex_e0.Thm_ReputationExit_proposition_5_v2_gaussian_prior

set_option autoImplicit false

open MeasureTheory Set NNReal ProbabilityTheory ReputationExit

theorem solution (cmax : ℝ) (hcmax : 0 < cmax) (kappa : ℝ → ℝ) (mu : ℝ)
    (hmu : mu ∈ Set.Ioo (0 : ℝ) 1) (v w : ℝ≥0) (hv : v ≠ 0) (hw : w ≠ 0)
    (clo chi : ℝ) (hclo : 0 < clo) (hchi : clo ≤ chi) :
    let G : RegimeGame := ⟨cmax, hcmax, kappa, mu, gaussianPDFReal mu v, gaussianPDFReal 0 w⟩
    ∃ ςt > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ςt,
      ∃ xstar θstar : ℝ → ℝ,
        (∀ c ∈ Set.Icc clo chi, G.SurvivesIDSDS ς c (RegimeGame.cutoff (xstar c)) ∧
          ∀ π : AttackProfile, G.SurvivesIDSDS ς c π →
            π.1 =ᵐ[G.signalLaw ς] (RegimeGame.cutoff (xstar c)).1) ∧
        StrictAntiOn θstar (Set.Icc clo chi) ∧
        ∀ c ∈ Set.Icc clo chi, ∀ θ : ℝ,
          θ ≤ G.attackMass ς (RegimeGame.cutoff (xstar c)).1 θ ↔ θ ≤ θstar c := by
  intro G
  obtain ⟨ςt, hςt, H⟩ :=
    ReputationExit.proposition_5_v2_gaussian_prior G mu v hv rfl clo chi hclo hchi
  exact ⟨ςt, hςt, fun ς hς =>
    H ς hς (ReputationExit.assumption_3_normal_normal cmax hcmax kappa mu hmu v w hv hw ς hς.1)⟩
