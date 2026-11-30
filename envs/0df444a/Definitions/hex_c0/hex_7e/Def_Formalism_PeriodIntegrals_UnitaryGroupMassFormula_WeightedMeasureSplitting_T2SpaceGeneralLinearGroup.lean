-- Prove2me | Definitions.hex_c0.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedMeasureSplitting_T2SpaceGeneralLinearGroup
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedMeasureSplitting_T2SpaceGeneralLinearGroup
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T12:20:49.609918+00:00
-- url     : https://prove2.me/theorems/c07ebc6e-29ed-5cbc-846c-57d370e6d059
-- title:
--   T2 Space General Linear Group
-- statement:
--   Definitions and structural lemmas for T2 Space General Linear Group, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WeightedMeasureSplitting/T2SpaceGeneralLinearGroup.lean

import Mathlib
import Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_Measures
import Definitions.hex_1f.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicLocalCompactness_T2SpaceTensorProductFiniteExtension
import Definitions.hex_4c.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_TopoAF
import Definitions.hex_01.hex_2a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_Closed
import Definitions.hex_a4.hex_f1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_TensTopOf
import Theorems.hex_a0.hex_be.Thm_PI_VolSemiDirect_W_continuous_lin
import Theorems.hex_db.hex_c5.Thm_PI_VolSemiDirect_W_isClosed_Nsub
import Theorems.hex_50.hex_b8.Thm_PI_VolSemiDirect_W_isClosed_spanR
import Theorems.hex_17.hex_d2.Thm_PI_VolSemiDirect_W_isClosed_stabT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.UnitaryGroupMassFormula.MeasWCore
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct
section Gen
variable {F E : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
  (R : Type) [CommRing R] [Algebra F R] [TopologicalSpace R] [IsTopologicalRing R]
  [LocallyCompactSpace R] [T2Space R] (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
theorem isClosed_uniFlag {m : ℕ} (Y : Fin m → Fin n → E) :
    IsClosed (uniFlag R σ J Y : Set (HA R σ J)) := by
  have : (uniFlag R σ J Y : Set (HA R σ J)) =
      ⋂ b, (fun g => lin R σ J g (ratV (F := F) R (Y b)) - ratV (F := F) R (Y b)) ⁻¹'
        (spanR (F := F) R Y {a | a < b} : Set (Fin n → R ⊗[F] E)) := by
    ext g
    simp only [Set.mem_iInter, Set.mem_preimage, SetLike.mem_coe]
    rfl
  rw [this]
  exact isClosed_iInter fun b =>
    (PI.VolSemiDirect.W.isClosed_spanR _ _).preimage
      ((PI.VolSemiDirect.W.continuous_lin R σ J _).sub continuous_const)
theorem isClosed_Hsub {r : ℕ} (P : Frame E n r) : IsClosed (Hsub R σ J P : Set (HA R σ J)) :=
  PI.VolSemiDirect.W.isClosed_stabT (R := R) (σ := σ) (J := J) _
theorem isClosed_Nsub {r : ℕ} (P : Frame E n r) : IsClosed (Nsub R σ J P : Set (HA R σ J)) := by
  have hset : (Nsub R σ J P : Set (HA R σ J)) = (uniFlag R σ J P.e : Set (HA R σ J)) ∩
      ⋂ v ∈ {v : Fin n → R ⊗[F] E | InXperp R σ J P v},
        (fun g : HA R σ J => lin R σ J g v - v) ⁻¹'
          (spanR (F := F) R P.e Set.univ : Set (Fin n → R ⊗[F] E)) := by
    ext g
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_setOf_eq, SetLike.mem_coe]
    rfl
  rw [hset]
  refine (isClosed_uniFlag R σ J P.e).inter (isClosed_biInter fun v _ => ?_)
  exact (PI.VolSemiDirect.W.isClosed_spanR (R := R) P.e _).preimage
    ((PI.VolSemiDirect.W.continuous_lin (R := R) (σ := σ) (J := J) v).sub continuous_const)
theorem isClosed_Ssub {r : ℕ} (P : Frame E n r) : IsClosed (Ssub R σ J P : Set (HA R σ J)) :=
  isClosed_uniFlag R σ J (F0 P)
instance lc_Hsub {r : ℕ} (P : Frame E n r) : LocallyCompactSpace (Hsub R σ J P) :=
  (isClosed_Hsub R σ J P).isClosedEmbedding_subtypeVal.locallyCompactSpace
instance lc_Nsub {r : ℕ} (P : Frame E n r) : LocallyCompactSpace (Nsub R σ J P) :=
  (isClosed_Nsub R σ J P).isClosedEmbedding_subtypeVal.locallyCompactSpace
instance lc_Ssub {r : ℕ} (P : Frame E n r) : LocallyCompactSpace (Ssub R σ J P) :=
  (isClosed_Ssub R σ J P).isClosedEmbedding_subtypeVal.locallyCompactSpace
instance t2Space_general_linear_group : T2Space (GL (Fin n) (R ⊗[F] E)) := Units.isEmbedding_embedProduct.t2Space
instance t2Space_hermitian_adeles : T2Space (HA R σ J) := inferInstanceAs (T2Space (HR R σ J))
end Gen
section NF
variable (F : Type) [Field F] [NumberField F]
instance lc_Fv (v : HeightOneSpectrum (𝓞 F)) : LocallyCompactSpace (Fv F v) :=
  (PI.AdicCompletionValuation.isCompact_adicCompletionIntegers F v).locallyCompactSpace_of_mem_nhds_of_addGroup
    ((PI.VolStabSW.TopoAF.isOpen_integers F v).mem_nhds (zero_mem _))
variable {F} {E : Type} [Field E] [Algebra F E] [FiniteDimensional F E] (σ : E →ₐ[F] E) {n : ℕ}
  (J : Matrix (Fin n) (Fin n) E)
instance sc_HAinf : SecondCountableTopology (HA (Ainf F) σ J) :=
  PI.VolStabSW.TopoAF.secondCountable_HA_of (Ainf F) σ J
instance sc_HAf : SecondCountableTopology (HA (Af F) σ J) :=
  PI.VolStabSW.TopoAF.secondCountable_HA_of (Af F) σ J
example (v : HeightOneSpectrum (𝓞 F)) {r : ℕ} (P : Frame E n r) :
    LocallyCompactSpace (Ssub (Fv F v) σ J P) := inferInstance
instance sc_subInf (K : Subgroup (HA (Ainf F) σ J)) : SecondCountableTopology K :=
  TopologicalSpace.Subtype.secondCountableTopology _
instance sc_subF (K : Subgroup (HA (Af F) σ J)) : SecondCountableTopology K :=
  TopologicalSpace.Subtype.secondCountableTopology _
example {r : ℕ} (P : Frame E n r) : SigmaCompactSpace (Hsub (Ainf F) σ J P) := inferInstance
example {r : ℕ} (P : Frame E n r) : SigmaCompactSpace (Nsub (Af F) σ J P) := inferInstance
end NF
end PI.UnitaryGroupMassFormula.MeasWCore


