-- Prove2me | Definitions.hex_59.hex_f7.Def_Formalism_LocalToGlobal_Columns_TiedUpDn
-- name    : Formalism_LocalToGlobal_Columns_TiedUpDn
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-09T00:04:12.167486+00:00
-- url     : https://prove2.me/theorems/59f7b72c-4df7-575c-983b-17c33206a473
-- title:
--   Tied Up Dn
-- statement:
--   Definitions and structural lemmas for Tied Up Dn, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedUpDn.lean

import Definitions.hex_04.hex_d2.Def_Formalism_LocalToGlobal_Columns_TiedUpDnB
import Definitions.hex_56.hex_9d.Def_Formalism_LocalToGlobal_Columns_TiedVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
instance tud_kerPrime {E : Type} [Field E] [NumberField E] (P : HeightOneSpectrum (𝓞 E)) :
    (RingHom.ker (Ideal.Quotient.mk P.asIdeal)).IsPrime :=
  RingHom.ker_isPrime _
section Comparison₂
variable {X : Fields} {Pr : Primes X} (hc : CMData X.F X.E) (hPr : Pr.Ok) (σ₀ : X.K →+* ℂ) (u : Pr.Word) {n : ℕ} [NeZero n]
  {cls : Type} (s : cls → DecoSet X.E n (Pr.vT u) Pr.vGs) (Q : StepCrd Pr σ₀ n fun c => (s c).1.L)
end Comparison₂
section Gen
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Λ : ∀ j, LevFam X.E X.K (R.N j) Pr.vGs)
  (hc : CMData X.F X.E) (hX : X.Ok) (hPr : Pr.Ok) (σ₀ : X.K →+* ℂ) (hσ : ∀ x : X.K, σ₀ (star x) = starRingEnd ℂ (σ₀ x))
  (u : Pr.Word) (i : ℕ) (c₀ : DiaG X.E (Pr.vT u)) (hS : DecoPtSurj hc (R.N i) (Pr.vT u) Pr.vGs)
abbrev tudR : StCl W Λ u i → DecoSet X.E (R.N i) (Pr.vT u) Pr.vGs := repD (colVal W u i (Pr.vT u) Pr.vGs) (Λ i)
abbrev tudK (Q : StepCrd Pr σ₀ (R.N i) fun c : StCl W Λ u i => (tudR W Λ u i c).1.L) :=
  clsG hc hX hPr σ₀ u (Λ i) c₀ (tudR W Λ u i) hS (fun c => (stepGSD W Λ u i).outSec.spec c) Q
abbrev tudUp (Q : StepCrd Pr σ₀ (R.N i) fun c : StCl W Λ u i => (tudR W Λ u i c).1.L) (P : Pr.vT u) (c : StCl W Λ u i)
    (z : ↥(dualL (hc.sig : X.E →+* X.E) Q.J (Q.lat c))) : StCl W Λ u i :=
  clsD (colVal W u i (Pr.vT u) Pr.vGs) (Λ i) ((tudR W Λ u i c).upL P (Pr.T u : 𝓞 X.E) (tiePr hc hPr σ₀ u (tudR W Λ u i) Q P c z))
abbrev tudDn (P : Pr.vT u) (c : StCl W Λ u i) (g : Module.Dual (𝓞 X.E ⧸ P.1.asIdeal) ((tudR W Λ u i c).lk P)) : StCl W Λ u i :=
  clsD (colVal W u i (Pr.vT u) Pr.vGs) (Λ i) ((tudR W Λ u i c).dnL P g)
end Gen
end Formalism.L2.Col


