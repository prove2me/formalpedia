-- Prove2me | solution 3 for GroundTheory.ProfCoh.mem_sInvariantSubgroup
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:59:02.605622+00:00
-- url     : https://prove2.me/submissions/f7223759-21e5-4bc0-a163-e8f3cc91fef6

import Mathlib
import Definitions.hex_01.hex_56.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_SUnits
import Definitions.hex_de.hex_c5.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_SPicDefs
import Definitions.hex_d6.hex_20.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_ValuationTransport
import Definitions.hex_db.hex_c6.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_SDivisor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped Pointwise
universe u
variable {F Ω : Type u} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsGalois F Ω]
variable (S : Set (HeightOneSpectrum (𝓞 F)))
omit [IsGalois F Ω]
theorem solution {x : (maxUnramifiedOutside F Ω S)ˣ} :
    x ∈ sInvariantSubgroup Ω S ↔ IsSInvariant S x := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold sInvariantSubgroup; try unfold IsSInvariant; first | tauto | simp_all | grind | aesop)
