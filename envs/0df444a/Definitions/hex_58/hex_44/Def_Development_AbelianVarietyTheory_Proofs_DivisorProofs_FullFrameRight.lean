-- Prove2me | Definitions.hex_58.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFrameRight
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFrameRight
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:02:50.82131+00:00
-- url     : https://prove2.me/theorems/5844f53a-be15-5c00-8492-dcb016804939
-- title:
--   Full Frame Right
-- statement:
--   Definitions and structural lemmas for Full Frame Right, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullFrameRight.lean

import Mathlib
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_cc.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsAtOfNorms
import Definitions.hex_f8.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AmpleOnAbelianBase
import Definitions.hex_46.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DegFrame
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_36.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HalfFlag
import Definitions.hex_a0.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinorAtZero
import Theorems.hex_59.hex_bd.Thm_Formalism_DivisionValues_GluingInclusion_lg
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_UnipotentInvariant_BiInvariant_transpose
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_f4.hex_45.Thm_ReciprocityTheory_PGsh_IsIntegralMat_mulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open scoped Classical
open MvPolynomial Formalism.BasicNotions.DV
open GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag
open GlobalTheory.Cartier GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.WholeFlag
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.WholeFlag
open IsDedekindDomain
variable {F : Type} [Field F] [NumberField F] {Y : Var F}
def HalfDataC {C : CxSt F} {g : ℕ} (A : Fin g → Adl C Y) (p : ℕ) : Prop :=
  ∃ (V : Cover Y) (W : Y.X.Opens) (ι : Type) (U : ι → V.X.Opens) (H : ι → Matrix (Fin (g + g)) (Fin g) V.G.functionField)
    (J : Matrix (Fin (g + g)) (Fin (g + g)) ℤ) (d : Y.X → Fin g → Y.Fnˣ) (T : Y.X → Matrix (Fin g) (Fin g) Y.Fn)
    (L : Fin g → LB V.X) (m : ℕ),
    IsUnit J.det ∧ genericPoint Y.X ∈ W ∧ 0 < m ∧
    (∀ x : V.X, ¬ IsUnit (p : V.X.presheaf.stalk x) → ∃ a, x ∈ U a) ∧
    (∀ i (x : V.X), ¬ IsUnit (p : V.X.presheaf.stalk x) → ∃ c, x ∈ (L i).U c) ∧
    (∀ y, (T y).BlockTriangular id ∧ ∀ i, T y i i = (d y i : Y.Fn)) ∧
    (∀ i y, UnitAt y (genAt (A i).D y * d y i)) ∧
    (∀ i, NormsAt V (L i) p ⊤ (fun y => genAt (A i).D y ^ m) fun v e y => m * (A i).lg v e y) ∧
    (∀ a (z : V.G), V.j z ∈ U a → ∀ k l, RegAt z ((H a * ((T (V.π z)).map V.φ)⁻¹) k l)) ∧
    ∀ (v : HeightOneSpectrum (𝓞 F)), resP v = p → ∀ (e : Ext v) (y : AlgPt Y), below y.1 ∈ W →
      ∀ (z : Sp (AlgebraicClosure F) ⟶ V.G) (yt : Sp e.O ⟶ V.X), z ≫ V.π = y.1 → spMap e.O.subtype ≫ yt = z ≫ V.j →
      ∃ ν : ℕ → ℝ, (∀ k, k ≤ g → 0 < ν k) ∧
        (∀ i : Fin g, (A i).lg v e y = Real.log (e.w (valAt y.1 (genAt (A i).D (below y.1) * d (below y.1) i))) +
          Real.log (ν ((i : ℕ) + 1)) - Real.log (ν (i : ℕ))) ∧
        ∀ a, ⊤ ≤ yt ⁻¹ᵁ U a →
          (∀ (k : ℕ) (hk : k ≤ g) (σ : Fin k → Fin (g + g)), e.w (minorAt (valMat V (H a) (T (below y.1)) z) k hk σ) ≤ ν k) ∧
          (∀ (k : ℕ) (hk : k ≤ g), ∃ σ : Fin k → Fin (g + g), e.w (minorAt (valMat V (H a) (T (below y.1)) z) k hk σ) = ν k) ∧
          (∀ u u' : Fin g → AlgebraicClosure F, (∀ r, e.w ((Matrix.mulVec (valMat V (H a) (T (below y.1)) z) u) r) ≤ 1) →
            (∀ r, e.w ((Matrix.mulVec (valMat V (H a) (T (below y.1)) z) u') r) ≤ 1) →
            e.w (dotProduct (Matrix.mulVec (valMat V (H a) (T (below y.1)) z) u)
              (Matrix.mulVec (J.map (Int.castRingHom (AlgebraicClosure F))) (Matrix.mulVec (valMat V (H a) (T (below y.1)) z) u'))) < 1) ∧
          ∀ b, ⊤ ≤ yt ⁻¹ᵁ U b → ∀ u : Fin g → AlgebraicClosure F,
            (∀ r, e.w ((Matrix.mulVec (valMat V (H a) (T (below y.1)) z) u) r) ≤ 1) →
            ∀ r, e.w ((Matrix.mulVec (valMat V (H b) (T (below y.1)) z) u) r - (Matrix.mulVec (valMat V (H a) (T (below y.1)) z) u) r) < 1
end GlobalTheory.WholeFlag
namespace GlobalTheory.WholeFlag.Glue
variable {K : Type} [Field K] {g : ℕ}
def cramerCol (H : Matrix (Fin (g + g)) (Fin g) K) (σ : ∀ k : ℕ, Fin k → Fin (g + g)) : Matrix (Fin (g + g)) (Fin g) K :=
  Matrix.of fun r k => minorAt H ((k : ℕ) + 1) k.2 (Fin.snoc (σ k) r) / minorAt H ((k : ℕ) + 1) k.2 (σ ((k : ℕ) + 1))
def rowSel {R : Type} [Semiring R] (τ : Fin g → Fin (g + g)) : Matrix (Fin g) (Fin (g + g)) R :=
  Matrix.of fun l r => if τ l = r then 1 else 0
def leftInv {R : Type} [CommRing R] (U : Matrix (Fin (g + g)) (Fin g) R) (τ : Fin g → Fin (g + g)) :
    Matrix (Fin g) (Fin (g + g)) R :=
  (rowSel τ * U : Matrix (Fin g) (Fin g) R)⁻¹ * rowSel τ
def antiDiag (R : Type) [Semiring R] (g : ℕ) : Matrix (Fin g) (Fin g) R :=
  Matrix.of fun i k => if (i : ℕ) + k = g - 1 then 1 else 0
def fullFrame {R : Type} [CommRing R] (U : Matrix (Fin (g + g)) (Fin g) R) (J : Matrix (Fin (g + g)) (Fin (g + g)) R)
    (Lft : Matrix (Fin g) (Fin (g + g)) R) : Matrix (Fin (g + g)) (Fin (g + g)) R :=
  Matrix.of fun r c => Fin.addCases (fun k => U r k) (fun k => (J⁻¹ * Lft.transpose * antiDiag R g) r k) c
end GlobalTheory.WholeFlag.Glue
end


