-- Prove2me | Definitions.hex_05.hex_54.Def_BrownianMotion_Verso_Brownian_F000
-- name    : BrownianMotion_Verso_Brownian_F000
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T07:29:56.88591+00:00
-- url     : https://prove2.me/theorems/0554f0e1-089d-4a37-87be-b9c841a43eb2
-- title:
--   BrownianMotion definitions: Brownian
-- statement:
--   This module preserves the definitions and supporting declarations in the Brownian development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Verso/Brownian.lean#L17-L114

import Definitions.hex_19.hex_87.Def_BrownianMotion_Gaussian_BrownianMotion_F001_BM8fd8dc52
import Definitions.hex_c5.hex_27.Def_BrownianMotion_Gaussian_BrownianMotion_F004
import Definitions.hex_4d.hex_a4.Def_SourceProof_0129182f737e7ec760682fd7
import Definitions.hex_df.hex_e9.Def_SourceProof_0a90446ad3ab5aba302d513d
import Definitions.hex_ff.hex_31.Def_SourceProof_202115d17665eb096f418438
import Definitions.hex_ac.hex_1f.Def_SourceProof_3845a5851d96579ed4e7c90a
import Definitions.hex_17.hex_5b.Def_SourceProof_3dfd4f35a41474c2bba37f54
import Definitions.hex_fc.hex_12.Def_SourceProof_41e5f79fb1647ccfbf308100
import Definitions.hex_cd.hex_71.Def_SourceProof_51aca6dd1e52e83edc140068
import Definitions.hex_c4.hex_56.Def_SourceProof_522fcc9ff7bd72eda9812aaf
import Definitions.hex_64.hex_ec.Def_SourceProof_582738e17a9391d521e60efa
import Definitions.hex_e6.hex_67.Def_SourceProof_7be8f6c16d4e97d51082b39d
import Definitions.hex_16.hex_ca.Def_SourceProof_84010917a1d157d861e40588
import Definitions.hex_71.hex_fc.Def_SourceProof_bb8be8dabfc382aa11dd0543
import Definitions.hex_e5.hex_90.Def_SourceProof_c2267ab766cfe47551974399
import Definitions.hex_d5.hex_47.Def_SourceProof_e2d211e45186ed99b59f2f41


/-!
# Verso file for the Brownian motion process

This file is used to generate the Verso manual page about Brownian motion.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal Topology
noncomputable section

abbrev Ω := ℝ≥0 → ℝ
variable {I : Finset ℝ≥0} {s t : ℝ≥0} {ω : Ω}

/- Projective family and limit -/

-- ANCHOR: Measures
example (I : Finset ℝ≥0) :
  brownianCovMatrix I = Matrix.of fun s t ↦ min s.1 t.1 := rfl
example (I : Finset ℝ≥0) :
    gaussianProjectiveFamily I =
      (multivariateGaussian 0 (brownianCovMatrix I)).map
      (MeasurableEquiv.toLp 2 (I → ℝ)).symm :=
  rfl
example : (gaussianLimit : Measure Ω) =
  projectiveLimit gaussianProjectiveFamily
    _root_.Prove2MeSourceProof.h_582738e17a9391d521e60efa := rfl
-- ANCHOR_END: Measures

instance : MeasureSpace Ω := ⟨gaussianLimit⟩
/- Brownian and its law. -/

-- ANCHOR: Brownian
def B : ℝ≥0 → Ω → ℝ := brownian
example (t : ℝ≥0) : HasLaw (B t) (gaussianReal 0 t) :=
  _root_.Prove2MeSourceProof.h_bb8be8dabfc382aa11dd0543
example (s t : ℝ≥0) : cov[B s, B t] = min s t :=
  _root_.Prove2MeSourceProof.h_51aca6dd1e52e83edc140068 s t
example (s t : ℝ≥0) :
    HasLaw (B s - B t) (gaussianReal 0 (nndist s t)) :=
  _root_.Prove2MeSourceProof.h_202115d17665eb096f418438
example (I : Finset ℝ≥0) :
    HasLaw (fun ω ↦ I.restrict (B · ω)) (gaussianProjectiveFamily I) :=
  _root_.Prove2MeSourceProof.h_c2267ab766cfe47551974399
-- ANCHOR_END: Brownian

/- Continuity. -/

-- ANCHOR: Continuity
example (ω : Ω) (t β : ℝ≥0) (hβ_pos : 0 < β) (hβ_lt : β < 2⁻¹) :
    ∃ U ∈ 𝓝 t, ∃ C, HolderOnWith C β (B · ω) U :=
  _root_.Prove2MeSourceProof.h_e2d211e45186ed99b59f2f41 ω t β hβ_pos hβ_lt
example (ω : Ω) : Continuous (B · ω) := _root_.Prove2MeSourceProof.h_0129182f737e7ec760682fd7 ω
-- ANCHOR_END: Continuity

/- Conclution: IsBrownian. In particular, IsGaussianProcess. -/

--ANCHOR: IsBrownian
example : IsBrownianReal B := _root_.Prove2MeSourceProof.h_7be8f6c16d4e97d51082b39d
example : IsGaussianProcess B := _root_.Prove2MeSourceProof.h_41e5f79fb1647ccfbf308100
example : HasLaw (fun ω ↦ (B · ω)) gaussianLimit := _root_.Prove2MeSourceProof.h_84010917a1d157d861e40588
-- ANCHOR_END: IsBrownian

/- Independent increments. -/

-- ANCHOR: HasIndepIncrements
example : HasIndepIncrements B := _root_.Prove2MeSourceProof.h_3845a5851d96579ed4e7c90a
example (X : ℝ≥0 → Ω → ℝ) (hX : AEMeasurable (fun ω ↦ (X · ω)))
    (law : ∀ t, HasLaw (X t) (gaussianReal 0 t)) (incr : HasIndepIncrements X) :
    HasLaw (fun ω ↦ (X · ω)) gaussianLimit :=
  (_root_.Prove2MeSourceProof.h_0a90446ad3ab5aba302d513d (hX := (incr.isPreBrownianReal_of_hasLaw law))) hX
-- ANCHOR_END: HasIndepIncrements

/- Other. -/

example {n : ℕ} (hn : 0 < n) :
    IsKolmogorovProcess B gaussianLimit (2 * n) n (Nat.doubleFactorial (2 * n - 1)) :=
  _root_.Prove2MeSourceProof.h_3dfd4f35a41474c2bba37f54 hn
-- ANCHOR: Transformations
variable {X : ℝ≥0 → Ω → ℝ}

example (hX : IsBrownianReal X) {c : ℝ≥0} (hc : c ≠ 0) :
    IsBrownianReal (fun t ω ↦ (√↑c)⁻¹ * X (c * t) ω) :=
  hX.smul hc
example (hX : IsBrownianReal X) (t₀ : ℝ≥0) :
    IsBrownianReal (fun t ω ↦ X (t₀ + t) ω - X t₀ ω) :=
  hX.shift t₀
example (hX : IsBrownianReal X) :
    IsBrownianReal (fun t ω ↦ t * (X (1 / t) ω)) :=
  (_root_.Prove2MeSourceProof.h_522fcc9ff7bd72eda9812aaf (h := hX))
example (hX : IsBrownianReal X) :
    ∀ᵐ ω, Filter.Tendsto (X · ω) (𝓝 0) (𝓝 0) :=
  hX.tendsto_nhds_zero
-- ANCHOR_END: Transformations

end


