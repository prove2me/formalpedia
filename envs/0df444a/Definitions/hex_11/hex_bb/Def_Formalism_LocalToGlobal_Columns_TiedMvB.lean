-- Prove2me | Definitions.hex_11.hex_bb.Def_Formalism_LocalToGlobal_Columns_TiedMvB
-- name    : Formalism_LocalToGlobal_Columns_TiedMvB
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-09T18:56:33.086503+00:00
-- url     : https://prove2.me/theorems/11bbfeb4-8b71-55a3-be2c-c10fb21a0f2f
-- title:
--   Tied Mv B
-- statement:
--   Definitions and structural lemmas for Tied Mv B, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedMvB.lean

import Definitions.hex_59.hex_f7.Def_Formalism_LocalToGlobal_Columns_TiedUpDn
import Definitions.hex_13.hex_1b.Def_Formalism_LocalToGlobal_Columns_LocalLevelIsKOneAtT
import Definitions.hex_01.hex_54.Def_Formalism_LocalToGlobal_Columns_TiedMvA
import Theorems.hex_44.hex_d4.Thm_Formalism_L2_Col_tud_ufGL_ratHom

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
section Lat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
variable {F : Type} [Field F] [NumberField F] [Algebra F E]
end Lat
section Move
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] (ST SG : Finset (Pl E)) (H : Subgroup (GLG E n SG))
omit [NeZero n] in

theorem tam_ufGL_mem (g : UF E n) : ufGL E n g ∈ URat hc n := by
  obtain ⟨γ, rfl⟩ := (ratHom_bijective hc n).2 g
  rw [tud_ufGL_ratHom]
  exact γ.2
end Move
section Moved
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) {n : ℕ} [NeZero n] {ST SG : Finset (Pl E)}
end Moved
section Crd
variable {X : Fields} {Pr : Primes X} (hc : CMData X.F X.E) {σ₀ : X.K →+* ℂ} {n : ℕ} {cls : Type}
  {L : cls → Submodule (𝓞 X.E) (Fin n → X.E)}
def tamG (Q : StepCrd Pr σ₀ n L) (g : UF X.E n) : UJ (hc.sig : X.E →+* X.E) Q.J :=
  ⟨ufGL X.E n g, by rw [Q.hJ]; exact tam_ufGL_mem hc n g⟩
end Crd
section Gen
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Λ : ∀ j, LevFam X.E X.K (R.N j) Pr.vGs)
  (hc : CMData X.F X.E) (hX : X.Ok) (hPr : Pr.Ok) (σ₀ : X.K →+* ℂ) (u : Pr.Word) (i : ℕ)
abbrev tamDil (P : Pr.vT u) (a : (𝓞 X.E ⧸ P.1.asIdeal)ˣ) (c : StCl W Λ u i) : StCl W Λ u i :=
  dilD (colVal W u i (Pr.vT u) Pr.vGs) (Λ i) P a c
abbrev tamMv (d₁ : DecoSet X.E (R.N i) (Pr.vT u) Pr.vGs) : UF X.E (R.N i) := ((stepGSD W Λ u i).outSec.mv d₁).1
variable (Q : StepCrd Pr σ₀ (R.N i) fun c : StCl W Λ u i => (tudR W Λ u i c).1.L)
end Gen
section Ad
variable {X : Fields} {Pr : Primes X} (hc : CMData X.F X.E) (hX : X.Ok) (hPr : Pr.Ok) (σ₀ : X.K →+* ℂ) (u : Pr.Word)
  {n : ℕ} [NeZero n] (Λ : LevFam X.E X.K n Pr.vGs)
  (c₀ : DiaG X.E (Pr.vT u)) (s : DecoCl n (Pr.vT u) Pr.vGs Λ.grp → DecoSet X.E n (Pr.vT u) Pr.vGs)
end Ad
end Formalism.L2.Col


