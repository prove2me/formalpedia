-- Prove2me | Definitions.hex_22.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DegreeCountCohomology_ArPresAlt
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DegreeCountCohomology_ArPresAlt
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T22:58:01.519866+00:00
-- url     : https://prove2.me/theorems/226e0e1d-151c-55cd-8e71-ec3e88a00c32
-- title:
--   Ar Pres Alt
-- statement:
--   Definitions and structural lemmas for Ar Pres Alt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/DegreeCountCohomology/ArPresAlt.lean

import Definitions.hex_a1.hex_d5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DegreeCountCohomology_IsDualPair
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal UpperTheory.V.W
namespace UpperTheory.V.Pa
variable {l : ℕ} [Fact l.Prime] {Lc : Loc} {G : Glob l Lc} {q d : ℕ}
structure ArPres (a : ArData G q d) (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] where
  S : Set (HeightOneSpectrum (𝓞 F))
  above : ∀ v : HeightOneSpectrum (𝓞 F), ((l : ℕ) : 𝓞 F) ∈ v.asIdeal → v ∈ S
  e : GS Ω S ≃ₜ* G.Γ
  e_ε : ∀ g, G.ε (e (toGS Ω S g)) = cycZ F Ω l g
  pl : ArData.W Lc q ≃ S
  pl_l : ∀ w, ((l : ℕ) : 𝓞 F) ∈ (pl w).1.asIdeal ↔ ∃ v, w = .inl v
  A : ArData.W Lc q → ValuationSubring Ω
  isOver : ∀ w, IsPlaceOver (A w) (pl w).1
  α : ∀ w, a.D w ≃ₜ* Dec (F := F) (A w)
  ι_eq : ∀ w g, a.ι w g = e (toGS Ω S (α w g : Formalism.ConjugateSelfDual.G F Ω))
  dv_eq : ∀ v, a.dv v = locDeg (pl (.inl v)).1
  ip : Fin d ≃ InfinitePlace F
  c : Fin d → Formalism.ConjugateSelfDual.G F Ω
  cc : ∀ i, IsCCAt (ip i) (c i)
  cw_eq : ∀ i, a.cw i = e (toGS Ω S (c i))
end UpperTheory.V.Pa


