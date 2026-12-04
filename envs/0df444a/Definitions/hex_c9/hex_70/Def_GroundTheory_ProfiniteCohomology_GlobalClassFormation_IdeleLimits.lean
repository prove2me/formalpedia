-- Prove2me | Definitions.hex_c9.hex_70.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits
-- name    : GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T14:06:24.280865+00:00
-- url     : https://prove2.me/theorems/c9704b9a-3643-5120-818a-f05db6bb675e
-- title:
--   Idele Limits
-- statement:
--   Definitions and structural lemmas for Idele Limits, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleLimits.lean

import Mathlib
import Definitions.hex_52.hex_f9.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_Places
import Definitions.hex_72.hex_8f.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_Sequence
import Definitions.hex_48.hex_11.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_Colimit
import Definitions.hex_4e.hex_d1.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_InfColimit
import Theorems.hex_fa.hex_d3.Thm_GroundTheory_ProfCoh_exists_infLocalInfl_eq
import Theorems.hex_f3.hex_2a.Thm_GroundTheory_ProfCoh_exists_infLocalTransition_eq_zero
import Theorems.hex_7e.hex_5a.Thm_GroundTheory_ProfCoh_exists_localInfl_eq
import Theorems.hex_0a.hex_6e.Thm_GroundTheory_ProfCoh_exists_localTransition_eq_zero
import Theorems.hex_2a.hex_13.Thm_GroundTheory_ProfCoh_infLocalTransition_comp_infLocalInfl
import Theorems.hex_80.hex_0a.Thm_GroundTheory_ProfCoh_localTransition_comp_localInfl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.ProfCoh
open CategoryTheory NumberField IntermediateField IsDedekindDomain GroundTheory.Global FiniteSubfield
  IdeleLimit DirectSum
open scoped Pointwise NumberField.LiesOver
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
variable (K : FiniteSubfield)
structure LocalEmbeddings where

  fin : ∀ v : HeightOneSpectrum (𝓞 K.1), ℚ̄ →ₐ[K.1] AlgebraicClosure (v.adicCompletion K.1)

  inf : ∀ v : InfinitePlace K.1, ℚ̄ →ₐ[K.1] AlgebraicClosure v.Completion
variable {K}
namespace LocalEmbeddings
variable (ι : LocalEmbeddings K)
def places : CompatiblePlaces K where
  fin v p := placeOfEmbedding (ι.fin v) p.1
  fin_liesOver v {p q} h := by
    haveI : Fact (p.1 ≤ q.1) := ⟨h⟩
    exact liesOver_placeOfEmbedding (ι.fin v)
  inf v p := infPlaceOfEmbedding (ι.inf v) p.1
  inf_liesOver v {p q} h := by
    haveI : Fact (p.1 ≤ q.1) := ⟨h⟩
    exact liesOver_infPlaceOfEmbedding (ι.inf v)
end LocalEmbeddings
variable (K) in

def localGaloisCohomology (n : ℕ) : Place K.1 → Type
  | .inl v => cohomology (galUnitsZ v.Completion (AlgebraicClosure v.Completion)) n
  | .inr v => cohomology (galUnitsZ (v.adicCompletion K.1) (AlgebraicClosure (v.adicCompletion K.1))) n
instance (n : ℕ) (v : Place K.1) : AddCommGroup (localGaloisCohomology K n v) := by
  rcases v with v | v <;> exact inferInstanceAs (AddCommGroup (cohomology _ n))
namespace LocalEmbeddings
variable (ι : LocalEmbeddings K) (n : ℕ)
def localInflHom : ∀ (v : Place K.1) (p : GLevel K),
    (ι.places.levelDecomposition n).L v p →+ localGaloisCohomology K n v
  | .inl v, p => (infLocalInfl (ι.inf v) p.1 n).hom.toAddMonoidHom
  | .inr v, p => (localInfl (ι.fin v) p.1 n).hom.toAddMonoidHom
set_option maxHeartbeats 8000000 in

def localLimit : LocalLimit (ι.places.levelDecomposition n) where
  T := localGaloisCohomology K n
  infl := ι.localInflHom n
  infl_compat v p q h z := by
    rcases v with v | v
    · haveI : Fact (p.1 ≤ q.1) := ⟨h⟩
      exact congrArg (fun φ => φ.hom z) (infLocalTransition_comp_infLocalInfl (ι.inf v) (F := p.1) (E := q.1) n)
    · haveI : Fact (p.1 ≤ q.1) := ⟨h⟩
      exact congrArg (fun φ => φ.hom z) (localTransition_comp_localInfl (ι.fin v) (F := p.1) (E := q.1) n)
  exists_infl v t := by
    rcases v with v | v
    · have h := exists_infLocalInfl_eq (ι.inf v) n t
      obtain ⟨p, y, hy⟩ := h
      exact ⟨p, y, hy⟩
    · have h := exists_localInfl_eq (ι.fin v) n t
      obtain ⟨p, y, hy⟩ := h
      exact ⟨p, y, hy⟩
  exists_lt_eq_zero v p z hz := by
    rcases v with v | v
    · have h := exists_infLocalTransition_eq_zero (ι.inf v) n p z hz
      obtain ⟨q, hpq, hq⟩ := h
      exact ⟨q, hpq, hq⟩
    · have h := exists_localTransition_eq_zero (ι.fin v) n p z hz
      obtain ⟨q, hpq, hq⟩ := h
      exact ⟨q, hpq, hq⟩
end LocalEmbeddings
def idelesLimitCohomologyEquiv (ι : LocalEmbeddings K) {n : ℕ} (hn : 1 ≤ n) :
    cohomology (limitRep K) n ≃+ ⨁ v : Place K.1, localGaloisCohomology K n v :=
  limitCohomologyEquiv (ι.places.levelDecomposition n) (ι.localLimit n) hn
end
end GroundTheory.ProfCoh


