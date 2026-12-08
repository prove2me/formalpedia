-- Prove2me | solution 3 for GroundTheory.Automorphic.GodementSection.mem_awayIntegral
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:07:20.11028+00:00
-- url     : https://prove2.me/submissions/3bf2b8c8-5319-465b-94e4-494e3edc294f

import Mathlib
import Definitions.hex_31.hex_e3.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionUnramified
import Definitions.hex_ff.hex_f0.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionLocal
import Definitions.hex_b4.hex_40.Def_GroundTheory_GlobalFields_KummerTheory_LocalIndexAtPlace
import Definitions.hex_61.hex_aa.Def_GroundTheory_AutomorphicForms_GL2_FiniteIdeleDecomp
import Definitions.hex_9e.hex_f6.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory Matrix Filter
  Topology
open scoped NumberField.AdeleRing Classical nonZeroDivisors
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GodementSection
open GroundTheory.Global GroundTheory.Automorphic.Adele2 IdeleGroup
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
theorem solution {S : Finset (HeightOneSpectrum (𝓞 K))} {a : FiniteAdeleRing (𝓞 K) K} :
    a ∈ awayIntegral S ↔ ∀ v ∉ S, a v ∈ v.adicCompletionIntegers K := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold awayIntegral; try unfold v.adicCompletionIntegers; first | tauto | simp_all | grind | aesop)
