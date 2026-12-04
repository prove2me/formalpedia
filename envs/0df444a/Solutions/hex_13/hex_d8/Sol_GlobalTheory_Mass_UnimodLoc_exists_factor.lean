-- Prove2me | solution 1 for GlobalTheory.Mass.UnimodLoc.exists_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:21:41.397556+00:00
-- url     : https://prove2.me/submissions/be3e8caa-7bb3-4c6e-bb97-e3d11c18e345

import Mathlib
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_ba.hex_18.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsCoprimeScaledIsometrySameSignature
import Definitions.hex_4f.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsPositiveAdd
import Definitions.hex_04.hex_30.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnramBridgeHolds
import Definitions.hex_8e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsometryOfUnimodularLatticesAtPlace
import Theorems.hex_40.hex_1f.Thm_GlobalTheory_SelfDualGenus_exists_eq_transpose_mul_map_locConj
import Theorems.hex_c1.hex_23.Thm_GlobalTheory_SelfDualGenus_locConj_locEmb
import Theorems.hex_a7.hex_9a.Thm_GlobalTheory_SelfDualGenus_locEmb_mem_locOrder_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.HermitianLatticesTheory
open ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.SelfDualGenus GlobalTheory.GenusSelfDual GlobalTheory.LocalIsomAt
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.UnimodLoc
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E)))
namespace GlobalTheory.Mass.UnimodLoc
theorem _root_.solution [Algebra.Unramified (𝓞 (maximalRealSubfield E)) (𝓞 E)]
    {A N : Matrix (Fin n) (Fin n) E} (hA : ∀ a b, cc (A a b) = A b a)
    (h1 : ∀ i j, A i j ∈ semiLoc v) (h2 : ∀ i j, N i j ∈ semiLoc v) (hAN : A * N = 1) :
    ∃ P : GL (Fin n) (LocAlg v), P.1 ∈ (locOrder v).toSubring.matrix ∧
      (P⁻¹).1 ∈ (locOrder v).toSubring.matrix ∧ A.map (locEmb v) = P.1ᵀ * P.1.map (locConj v) :=
  exists_eq_transpose_mul_map_locConj v (N := N.map (locEmb v))
    (fun i j => (locEmb_mem_locOrder_iff v _).2 (h1 i j))
    (fun i j => (locEmb_mem_locOrder_iff v _).2 (h2 i j))
    (by rw [← Matrix.map_mul, hAN, Matrix.map_one _ (map_zero _) (map_one _)])
    (fun i j => by
      change locConj v (locEmb v (A i j)) = locEmb v (A j i)
      rw [locConj_locEmb, hA])
end GlobalTheory.Mass.UnimodLoc
