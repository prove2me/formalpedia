-- Prove2me | Definitions.hex_32.hex_37.Def_Formalism_LocalToGlobal_Columns_MtHeckeLoc
-- name    : Formalism_LocalToGlobal_Columns_MtHeckeLoc
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-08T17:24:51.413346+00:00
-- url     : https://prove2.me/theorems/323766a8-d65c-5032-a719-61f21388a2da
-- title:
--   Mt Hecke Loc
-- statement:
--   Definitions and structural lemmas for Mt Hecke Loc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/MtHeckeLoc.lean

import Mathlib
import Definitions.hex_3b.hex_18.Def_Formalism_LocalToGlobal_Columns_TiedUpDnLoc
import Definitions.hex_c8.hex_08.Def_Formalism_LocalToGlobal_Columns_HeckeSpCount
import Definitions.hex_a3.hex_ce.Def_Formalism_LocalToGlobal_Columns_TiedUpDnA
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_76.hex_6a.Def_Formalism_LocalToGlobal_Columns_MtHeckeKv
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a5.hex_c2.Thm_Formalism_L2_Col_BasePi_star_ne_zero
import Theorems.hex_dc.hex_f7.Thm_Formalism_L2_Col_rll_put_mem_UAd
import Theorems.hex_a4.hex_c4.Thm_Reformulated_AutPerF_AinfInv_algebraMap_injective
import Theorems.hex_81.hex_85.Thm_Reformulated_AutPerF_BcrisPlus_algebraMap_injective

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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.UG Formalism.UG.P
open Formalism.L2.DIV (Pl kP St redAt redFn resS)
section MhlLoc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {n : ℕ}
end MhlLoc
section MhlOver
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
end MhlOver
section MhlElt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
theorem mhl_redA_unit {Q : Pl E} (w : 𝓞 E) {u : E ⊗[F] Formalism.L2.Herm.Af F} (h : IntAtA Q u) :
    redA Q (iA F E (algebraMap (𝓞 E) E w) * u) = Ideal.Quotient.mk Q.asIdeal w * redA Q u := by
  obtain ⟨s, hs, hm⟩ := h
  exact redA_smul Q hs hm w
def mhlA (π : 𝓞 E) : E := algebraMap (𝓞 E) E π * (star (algebraMap (𝓞 E) E π))⁻¹
theorem mhl_alg_ne {π : 𝓞 E} (hπ0 : π ≠ 0) : algebraMap (𝓞 E) E π ≠ 0 := by
  rw [Ne, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 E) E)]
  exact hπ0
theorem mhlA_ne {π : 𝓞 E} (hπ0 : π ≠ 0) : mhlA π ≠ 0 :=
  mul_ne_zero (mhl_alg_ne hπ0) (inv_ne_zero (star_ne_zero.2 (mhl_alg_ne hπ0)))
theorem mhlA_star_mul {π : 𝓞 E} (hπ0 : π ≠ 0) : star (mhlA π) * mhlA π = 1 := by
  have h1 := mhl_alg_ne hπ0
  have h2 : star (algebraMap (𝓞 E) E π) ≠ 0 := star_ne_zero.2 h1
  unfold mhlA
  rw [star_mul', star_inv₀, star_star]
  field_simp
def mhlDiag (n : ℕ) (π : 𝓞 E) (k : ℕ) : Fin n → E := fun i => if i.1 < k then mhlA π else 1
theorem mhlDiag_ne {n : ℕ} {π : 𝓞 E} (hπ0 : π ≠ 0) (k : ℕ) (i : Fin n) : mhlDiag n π k i ≠ 0 := by
  unfold mhlDiag
  split_ifs
  · exact mhlA_ne hπ0
  · exact one_ne_zero
def mhlD (n : ℕ) {π : 𝓞 E} (hπ0 : π ≠ 0) (k : ℕ) : GL (Fin n) E :=
  ⟨Matrix.diagonal (mhlDiag n π k), Matrix.diagonal fun i => (mhlDiag n π k i)⁻¹,
    by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext i; exact mul_inv_cancel₀ (mhlDiag_ne hπ0 k i),
    by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext i; exact inv_mul_cancel₀ (mhlDiag_ne hπ0 k i)⟩
theorem mhlD_mem (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) {π : 𝓞 E} (hπ0 : π ≠ 0) (k : ℕ) : mhlD n hπ0 k ∈ URat hc n := by
  show Formalism.UG.cT (hc.sig : E →+* E) (Matrix.diagonal (mhlDiag n π k)) * 1 * Matrix.diagonal (mhlDiag n π k) = 1
  rw [Matrix.mul_one, Formalism.UG.cT, Matrix.diagonal_map (map_zero _), Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_one]
  congr 1
  funext i
  show star (mhlDiag n π k i) * mhlDiag n π k i = 1
  unfold mhlDiag
  split_ifs
  · exact mhlA_star_mul hπ0
  · rw [star_one, one_mul]
def mhlEta (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] (v : HeightOneSpectrum (𝓞 F)) {π : 𝓞 E} (hπ0 : π ≠ 0) (k : ℕ) : UAd hc n :=
  ⟨rll_put n v (bc (prV (E := E) v) (bc (iA F E) (mhlD n hπ0 k))),
    rll_put_mem_UAd hc n v (afsplit_bc_mem hc.sig 1 v _ (ratIn hc n ⟨_, mhlD_mem hc n hπ0 k⟩).2)⟩
end MhlElt
section MhlNbr
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
structure MhlUnif (Pb : Pl E) where

  π : 𝓞 E

  c : 𝓞 E
  hπ : π ∈ Pb.asIdeal
  hπP : π ∉ (conjPrime₂ Pb).asIdeal
  hπ0 : π ≠ 0
  hc : c ∉ Pb.asIdeal
  hcπ : ∀ p ∈ Pb.asIdeal, ∃ t : 𝓞 E, c * p = π * t
variable (hc : Formalism.BasicNotions.CMData F E) {n : ℕ} [NeZero n] {v : HeightOneSpectrum (𝓞 F)} {Pb : Pl E} (U : MhlUnif Pb) (k : ℕ)
end MhlNbr
section MhlHk
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) {n : ℕ} [NeZero n] {v : HeightOneSpectrum (𝓞 F)} {Pb : Pl E} (U : MhlUnif Pb) (k : ℕ)
theorem mhl_intAt_of_int {Q : Pl E} {a : E ⊗[F] Formalism.L2.Herm.Af F} (h : a ∈ Formalism.L2.Herm.intAf F E) : IntAtA Q a :=
  ⟨1, fun h1 => Q.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1), by rw [map_one, map_one, one_mul]; exact h⟩
def mhlPhi (x : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) (Pb : Pl E) {k : ℕ} (hk : k ≤ n) :
    Formalism.UG.CS.globLat x (stdLat E n) →ₗ[𝓞 E] (Fin k → 𝓞 E ⧸ Pb.asIdeal) where
  toFun z i := redA Pb (pullV x z.1 ⟨i.1, lt_of_lt_of_le i.2 hk⟩)
  map_add' z w := by
    funext i
    have hz := (mem_globLat x z.1).1 z.2 ⟨i.1, lt_of_lt_of_le i.2 hk⟩
    have hw := (mem_globLat x w.1).1 w.2 ⟨i.1, lt_of_lt_of_le i.2 hk⟩
    have h1 : (1 : 𝓞 E) ∉ Pb.asIdeal := fun h1 => Pb.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
    show redA Pb (pullV x (z.1 + w.1) _) = redA Pb (pullV x z.1 _) + redA Pb (pullV x w.1 _)
    rw [pullV_add]
    exact redA_add Pb h1 (by rw [map_one, map_one, one_mul]; exact hz) (by rw [map_one, map_one, one_mul]; exact hw)
  map_smul' r z := by
    funext i
    have hz := (mem_globLat x z.1).1 z.2 ⟨i.1, lt_of_lt_of_le i.2 hk⟩
    show redA Pb (pullV x (r • z.1) _) = Ideal.Quotient.mk Pb.asIdeal r * redA Pb (pullV x z.1 _)
    rw [pullV_osmul]
    exact mhl_redA_unit r (mhl_intAt_of_int hz)
end MhlHk
section MhlSurj
end MhlSurj
section MhlSurj2
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) {n : ℕ} [NeZero n] {v : HeightOneSpectrum (𝓞 F)} {Pb : Pl E} (U : MhlUnif Pb) (k : ℕ)
end MhlSurj2
section MhlSurj3
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) {n : ℕ} [NeZero n] {v : HeightOneSpectrum (𝓞 F)} {Pb : Pl E} (U : MhlUnif Pb) (k : ℕ)
end MhlSurj3
section MhlBij
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) {n : ℕ} [NeZero n] {v : HeightOneSpectrum (𝓞 F)} {Pb : Pl E} (U : MhlUnif Pb) (k : ℕ)
def mhlCosets (v : HeightOneSpectrum (𝓞 F)) {Pb : Pl E} (U : MhlUnif Pb) (k : ℕ) : Set (UAd hc n ⧸ mhlKv hc n v) :=
  {c | ∃ κ₁ ∈ mhlKv hc n v, ∃ κ₂ ∈ mhlKv hc n v,
    (QuotientGroup.mk (κ₁ * mhlEta hc n v U.hπ0 k * κ₂) : UAd hc n ⧸ mhlKv hc n v) = c}
end MhlBij
end Formalism.L2.Col


