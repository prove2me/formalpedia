-- Prove2me | Definitions.hex_15.hex_c8.Def_Formalism_LocalToGlobal_Columns_FreePointColumnFormula
-- name    : Formalism_LocalToGlobal_Columns_FreePointColumnFormula
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T01:15:56.760563+00:00
-- url     : https://prove2.me/theorems/15c81d44-af5a-5ade-adb7-dd34457bca03
-- title:
--   Free Point Column Formula
-- statement:
--   Definitions and structural lemmas for Free Point Column Formula, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FreePointColumnFormula.lean

import Definitions.hex_ef.hex_01.Def_Formalism_LocalToGlobal_Columns_ReductionExistsInLatticeStabilizerHolds
import Definitions.hex_1f.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnfoldingEquivalence_CompSymmComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
section Reps
open Classical
variable {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
end Reps
section Perm
end Perm
section Alg
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n' n c : ℕ}
def freeCoordinatesTransform (y : HomE E n' n) (r : Sp E (n' + (c + 1)) ≃ₗ[E] Sp E (n' + (c + 1))) (t : Loc.FC n' (c + 1) n c → E) :
    Loc.FC n' (c + 1) n c → E :=
  fun p => (Loc.xx1 y t ∘ₗ r.toLinearMap) (Pi.single p.1.2 1) p.1.1
end Alg
section An
open Classical
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ} {n' n c : ℕ}
def clS_phi (y : HomE E n' n) (r : Sp E (n' + (c + 1)) ≃ₗ[E] Sp E (n' + (c + 1))) (t : Loc.FC n' (c + 1) n c → E)
    (p : Loc.FC n' (c + 1) n c) : E :=
  ∑ s' : Fin (n' + (c + 1)), if s'.1 < p.1.2.1 then r (Pi.single p.1.2 1) s' * Loc.xx1 y t (Pi.single s' 1) p.1.1 else 0
end An
section Main
open Classical
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ} {K : Type} [Field K] {n' n c : ℕ}
def clS_G (psi : E → K) (Ψ : Loc.SF E K (n' + (c + 1)) (n + c)) (yj : HomE E n' n) (u : Loc.FC n' (c + 1) n c → E) : K :=
  Ψ (Loc.xx1 yj u) * psi (-Loc.chArg (n' := n') (c' := c + 1) (n := n) (c := c) (Loc.xx1 yj u))
def clS_rp (P : HeightOneSpectrum (𝓞 E)) (q A B : ℕ) (v : E) : E :=
  if h : ∃ u ∈ LocE.valsQ E q A B, IntAt P ((v - u) / (q : E) ^ B) then h.choose else 0
end Main
end Formalism.L2.Col


