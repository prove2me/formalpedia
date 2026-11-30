-- Prove2me | Definitions.hex_b5.hex_66.Def_RPLib_FX_EtPBCC3_027
-- name    : RPLib_FX_EtPBCC3_027
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-11-27T14:08:33.907388+00:00
-- url     : https://prove2.me/theorems/b5660d6b-08e7-5c0c-9011-7f2d6299a5a1
-- title:
--   Compactly supported étale cohomology of affine space with Tate twists, library file 027
-- statement:
--   File 027 of the library for compactly supported étale cohomology of affine space with Tate twists: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtPBC_C3_LinG`: S4-EtPBC-C3, part 2b: `H¹(G_m, Λ) ≃ₗ[Λ] Λ`
--
--   **Formalization note.** One file of a library formalizing the étale cohomology with compact supports of affine space over an algebraically closed field $K$ with Tate-twisted coefficients: for $\Lambda$ a finite ring with $\ell^m \Lambda = 0$ ($\ell$ invertible in $K$) and $\Lambda(k)$ the constant sheaf $(\Lambda \otimes \mu_{\ell^m})^{\otimes k}$, $H^q_c(\mathbb{A}^{n+1}_K, \Lambda(k)) = 0$ for $q \ne 2n+2$ and $H^{2n+2}_c(\mathbb{A}^{n+1}_K, \Lambda(n+1)) \cong \Lambda$ $\Lambda$-linearly, via $R^q \mathrm{pr}_!$ of the relative affine line and induction on the dimension. It builds on the proper base change libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*`, `RPLib_FX_EtPBCC2_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   SGA 4, Exposé XVII (P. Deligne, cohomologie à supports propres) and Exposé XVIII, 2.9 (P. Deligne, morphisme trace), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Arcata], Lecture Notes in Math. 569 (1977); J. S. Milne, Étale Cohomology, Princeton University Press (1980), Chapter VI

import Mathlib
import Definitions.hex_62.hex_42.Def_RPLib_FX_EtPBCC3_022

/-!
# Compactly supported étale cohomology of affine space with Tate twists, library file 027

Declarations of the formalization of compactly supported étale cohomology of affine space over an
algebraically closed field with Tate-twisted coefficients: H^q_c(A^(n+1), Λ(k)) = 0 for q ≠ 2n+2 and
H^(2n+2)_c(A^(n+1), Λ(n+1)) ≃ Λ, Λ-linearly, re-hosted declaration by declaration from the library
modules below, on top of the proper base change libraries RPLib_FX_EtPBC, RPLib_FX_EtPBCB,
RPLib_FX_EtPBCC1 and RPLib_FX_EtPBCC2. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtPBC_C3_LinG`: S4-EtPBC-C3, part 2b: `H¹(G_m, Λ) ≃ₗ[Λ] Λ`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtPBC_C3_LinG =====
section

/-!
# S4-EtPBC-C3, part 2b: `H¹(G_m, Λ) ≃ₗ[Λ] Λ`

* **`Gm.nonempty_h1EquivL`**: `H¹(G_m, Λ) ≃ₗ[Λ] Λ` (`Gm.nonempty_h1Equiv`, `Λ`-linear, via `h1EquivL`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPBC.C3

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLin
  RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtSheaves.TorSec

section Gm

variable (k : Type) [Field k] [IsAlgClosed k]

/-- **`H^1(G_m, Λ) ≃ₗ[Λ] Λ`** (`k` algebraically closed, `lⁿ Λ = 0`, `l` invertible in `k`). -/
theorem Gm.nonempty_h1EquivL {Λ : Type} [CommRing Λ] {l n : ℕ} [Fact l.Prime] (hn : 0 < n) (hl : (l : k) ≠ 0)
    (hΛ : ((l ^ n : ℕ) : Λ) = 0) : Nonempty (H Λ (unitSh Λ (Gm k)) 1 ≃ₗ[Λ] Λ) := by
  have hlp : l.Prime := Fact.out
  have : NeZero (l ^ n) := ⟨pow_ne_zero _ hlp.ne_zero⟩
  have hN : ((l ^ n : ℕ) : k) ≠ 0 := by rw [Nat.cast_pow]; exact pow_ne_zero _ hl
  obtain ⟨ζ0, hζ0⟩ := exists_primitiveRoot_of_ne (k := k) hN
  have hinj : Function.Injective ((algebraMap (RatFunc k) (maxUnram (LX k) (RatFunc k))).comp
      (algebraMap k (RatFunc k))) :=
    (algebraMap (RatFunc k) (maxUnram (LX k) (RatFunc k))).injective.comp (algebraMap k (RatFunc k)).injective
  have hζ := hζ0.map_of_injective hinj
  have hζΓ : ∀ σ ∈ (⊤ : Subgroup (Pi1 (LX k) (RatFunc k))),
      σ (((algebraMap (RatFunc k) (maxUnram (LX k) (RatFunc k))).comp (algebraMap k (RatFunc k))) ζ0) =
        ((algebraMap (RatFunc k) (maxUnram (LX k) (RatFunc k))).comp (algebraMap k (RatFunc k))) ζ0 :=
    fun σ _ => AlgEquiv.commutes σ _
  obtain ⟨γ0, hγ0⟩ := LX.exists_root_X k hN
  have hγ00 : γ0 ≠ 0 := by
    rintro rfl
    rw [zero_pow (NeZero.ne _)] at hγ0
    exact (_root_.map_ne_zero _).2 RatFunc.X_ne_zero hγ0.symm
  have hγ : ((Units.mk0 γ0 hγ00 : (maxUnram (LX k) (RatFunc k))ˣ) : maxUnram (LX k) (RatFunc k)) ^ (l ^ n) =
      algebraMap (RatFunc k) _ RatFunc.X := hγ0
  obtain ⟨σ₁, h1⟩ := LX.exists_kchar_eq_one hn hζ hζΓ hγ
  have hM : ∀ v : stalk Λ (unitSh Λ (Spec (CommRingCat.of (LX k)))) (genPt (LX k)), (l ^ n) • v = 0 := by
    intro v
    rw [← Nat.cast_smul_eq_nsmul Λ, hΛ, zero_smul]
  exact ⟨(h1EquivL (LX k) (RatFunc k) (isLisse_unitSh (Λ := Λ) (X := Spec (CommRingCat.of (LX k))))).trans
    ((LX.h1LinEquiv _ (LX.fibRep_unitSh k) hM hζ hζΓ hγ h1).trans
      (constStalkIso Λ (geomPtAt (genPt (LX k))) (ModuleCat.of Λ Λ)).toLinearEquiv)⟩

end Gm

end RamanujanPetersson.EtPBC.C3

end

end


