-- Prove2me | Definitions.hex_aa.hex_d1.Def_Formalism_LocalToGlobal_Columns_RecLevelSym
-- name    : Formalism_LocalToGlobal_Columns_RecLevelSym
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T10:18:23.608079+00:00
-- url     : https://prove2.me/theorems/aad15de2-31e3-55ce-b22c-f614daa375ac
-- title:
--   Rec Level Sym
-- statement:
--   Definitions and structural lemmas for Rec Level Sym, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelSym.lean

import Definitions.hex_f5.hex_e7.Def_Formalism_LocalToGlobal_Columns_RecLevelDiv
import Definitions.hex_ad.hex_77.Def_Formalism_LocalToGlobal_Columns_RowFormsSym
import Theorems.hex_a1.hex_94.Thm_Formalism_BasicNotions_Ranks_r_eq
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_6f.hex_0e.Thm_Formalism_L2_Col_N_eq_blocks

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
namespace Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn)
section ColsSym
open Formalism.BasicNotions (Ranks)
variable {X : Fields} {Pr : Primes X} {R : Ranks}
theorem r_le_N_of_le {j : ℕ} (hj : R.m ≤ j + 1) : R.r ≤ R.N j := by
  have h1 := N_eq_blocks R j
  have h2 := Ranks.r_eq (R := R)
  rw [h1]
  generalize j * R.t = z at *
  omega
theorem colK_le_N (R : Ranks) (j : ℕ) : R.k ≤ R.N j := by
  rw [N_eq_blocks]
  exact le_add_right (Nat.le_add_right _ _)
theorem Y_eq_X_add {j : ℕ} (hj : j + 1 ≤ R.m) : R.r + j * R.t = R.N j + (R.m - 1 - j) := by
  have h1 := N_eq_blocks R j
  have h2 := Ranks.r_eq (R := R)
  rw [h1]
  generalize j * R.t = z at *
  omega
theorem r_le_Y {j : ℕ} (hj : j + 1 ≤ R.m) : R.r ≤ R.N j + (R.m - 1 - j) := by
  rw [← Y_eq_X_add hj]
  exact Nat.le_add_right _ _
def colLevSym (Ch : Chars X Pr R.m) (j : ℕ) : LevFam X.E X.K (R.N j) Pr.vGs := fun w =>
  if j = 0 then colLev Ch j w
  else if h1 : j + 1 < R.m then
    ⟨(HJsym (𝓞 X.E ⧸ w.1.asIdeal) (R.N j + (R.m - 1 - j)) R.k R.r R.t j R.rS (r_le_Y (by omega))).comap
        (insGL (𝓞 X.E ⧸ w.1.asIdeal) (R.N j) (R.m - 1 - j) R.k (R.N j + (R.m - 1 - j)) (colK_le_N R j) rfl),
      (lamJsym (Ch.psi0 w) (extChi fun s => Ch.chi s w) (R.N j + (R.m - 1 - j)) R.k R.r R.t j R.rS (r_le_Y (by omega))).comp
        ((insGL (𝓞 X.E ⧸ w.1.asIdeal) (R.N j) (R.m - 1 - j) R.k (R.N j + (R.m - 1 - j)) (colK_le_N R j) rfl).subgroupComap _)⟩
  else if hj : j + 1 = R.m then
    ⟨HJsym (𝓞 X.E ⧸ w.1.asIdeal) (R.N j) R.k R.r R.t j R.rS (r_le_N_of_le hj.ge),
      lamJsym (Ch.psi0 w) (extChi fun s => Ch.chi s w) (R.N j) R.k R.r R.t j R.rS (r_le_N_of_le hj.ge)⟩
  else
    ⟨HXmsym (𝓞 X.E ⧸ w.1.asIdeal) (R.N j) R.k R.r R.t R.m R.rS (r_le_N_of_le (by omega)),
      lamXmsym (Ch.psi0 w) (extChi fun s => Ch.chi s w) (R.N j) R.k R.r R.t R.m R.rS (r_le_N_of_le (by omega))⟩
@[reducible] def colGSDSym (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m) (u : Pr.Word) (j : ℕ) : GSD X.K :=
  formGSD (colVal W u j (Pr.vT u) Pr.vGs) (colLevSym Ch j)
variable (hc : Formalism.BasicNotions.CMData X.F X.E) (Ch : Chars X Pr R.m)
def colUSym (u : Pr.Word) (j : ℕ) : Subgroup (GL (Fin (R.N j)) (X.E ⊗[X.F] Formalism.L2.Herm.Af X.F)) :=
  levU hc (R.N j) (Pr.vT u) Pr.vGs (colLevSym Ch j).grp
def colTypSym (u : Pr.Word) (j : ℕ) : colUSym hc Ch u j →* X.Kˣ := levTyp (colLevSym Ch j).chr
end ColsSym
section SymTies
open Formalism.BasicNotions (Ranks)
variable {X : Fields} {Pr : Primes X} {R : Ranks} (hc : Formalism.BasicNotions.CMData X.F X.E) (Ch : Chars X Pr R.m)
end SymTies
section SymDivTies
variable {κ : Type} [CommRing κ] {K : Type} [Field K]
def SPsymF (n k : ℕ) : Finset ℕ := (Finset.range (n - 1)).filter fun i => i + 1 ≠ k
end SymDivTies
section SymRanks
open Formalism.BasicNotions (Ranks)
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
end SymRanks
end Formalism.L2.Col


