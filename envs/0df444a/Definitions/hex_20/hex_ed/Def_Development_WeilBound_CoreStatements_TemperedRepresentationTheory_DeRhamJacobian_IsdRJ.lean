-- Prove2me | Definitions.hex_20.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_DeRhamJacobian_IsdRJ
-- name    : Development_WeilBound_CoreStatements_TemperedRepresentationTheory_DeRhamJacobian_IsdRJ
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T23:24:35.988476+00:00
-- url     : https://prove2.me/theorems/20edbf5f-e7f3-5035-887e-ecf0f9200cd3
-- title:
--   Isd RJ
-- statement:
--   Definitions and structural lemmas for Isd RJ, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/DeRhamJacobian/IsdRJ.lean

import Mathlib
import Definitions.hex_98.hex_bb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__HeckeLAdicCharacterDeRham_3b9264f2cb74b969
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal
namespace PositivityTheory.HodgeLocalCharacter.HLC
def toGL1 (R : Type) [CommRing R] : Rˣ →* GL (Fin 1) R :=
  Units.map (Matrix.scalar (Fin 1) : R →+* Matrix (Fin 1) (Fin 1) R).toMonoidHom
def IsdRJ {l : ℕ} [Fact l.Prime] {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω] {Gw : Subgroup (Ω ≃ₐ[E] Ω)}
    {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O] (Bw : LocBridge l E Ω Gw O) (P : LocPrime l)
    (LL' : FinExt l) (ψ : ↥Gw →* (↥LL'.1)ˣ) (J : (↥Bw.Kw.1 →ₐ[ℚ_[l]] ↥LL'.1) → ℤ) : Prop :=
  Bw.IsdRE P LL' ((toGL1 ↥LL'.1).comp ψ) ∧
    ∀ τ' a, Bw.multE P LL' ((toGL1 ↥LL'.1).comp ψ) τ' a = if a = J τ' then 1 else 0
end PositivityTheory.HodgeLocalCharacter.HLC


