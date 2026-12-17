-- Prove2me | Definitions.hex_98.hex_5a.Def_RPLib_FX_MoB_036
-- name    : RPLib_FX_MoB_036
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T17:34:41.331486+00:00
-- url     : https://prove2.me/theorems/985a2dbb-7340-5703-bd13-5bac5ddc6086
-- title:
--   Katz's fourth-moment reduction, library file 036
-- statement:
--   File 036 of the library for Katz's fourth-moment reduction: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_MomentB_Fo3`: S4-MomentB, item 6b (B6, characteristic 2): `|H⁴_c(A², E)| ≤ (|Λ| · (Q · Q · Q^Q))³`
--
--   **Formalization note.** One file of a library formalizing Katz's bound on the fourth moment of the monodromy of his auxiliary sheaf (M4 <= 2 in odd characteristic, M4 <= 3 in characteristic 2), from his reduction of the fourth moment (`momentIso`): for a lisse sheaf $\mathcal F$ on $\mathbb A^1$ over $\overline{\mathbb F}_q$ and $\mathcal G = R^1 \mathrm{pr}_!(\mathrm{pr}_T^*\mathcal F \otimes \mathcal L_\psi(T^N + aT + bT^e))$ on $\mathbb A^2$ (and $\overline{\mathcal G}$ the same with $\mathcal F^\vee$ and $-\psi$), $H^n_c(\mathbb A^2, \mathcal G \otimes \mathcal G \otimes \overline{\mathcal G} \otimes \overline{\mathcal G})$ is isomorphic to $H^n_c(\mathbb A^4, i_* i^* W)$ for the subvariety $V : T_0 + T_1 = T_2 + T_3, T_0^e + T_1^e = T_2^e + T_3^e$ of $\mathbb A^4$, by four Leray steps along $\mathbb A^6 \to \mathbb A^2$, a second Leray step along $\mathbb A^6 \to \mathbb A^4$ and Fourier orthogonality. It builds on the published libraries `RPLib_FX_MoA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1_*`, `RPLib_FX_FourC_*`, `RPLib_FX_RkF_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132 (the fourth moment, pp. 29-35); P. Deligne, Cohomologie etale (SGA 4 1/2), Sommes trig.; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_ee.hex_51.Def_RPLib_FX_MoB_028
import Definitions.hex_97.hex_8f.Def_RPLib_FX_MoB_033
import Definitions.hex_44.hex_ad.Def_RPLib_FX_MoB_034

/-!
# Katz's fourth-moment bound, library file 036

Declarations of the formalization of Katz's upper bound for the fourth moment M4 of the geometric monodromy of
the auxiliary sheaf G on the affine plane (M4 <= 2 in odd characteristic, M4 <= 3 in characteristic 2) from the
moment reduction (momentIso), excision, Kunneth on A^2 and the H^2_c(A^1, End F) bound, re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_MoA_*, RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_FourC_*, RPLib_FX_RkF_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_MomentB_Fo3`: S4-MomentB, item 6b (B6, characteristic 2): `|H⁴_c(A², E)| ≤ (|Λ| · (Q · Q · Q^Q))³`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_MomentB_Fo3 =====
section

/-!
# S4-MomentB, item 6b (B6, characteristic 2): `|H⁴_c(A², E)| ≤ (|Λ| · (Q · Q · Q^Q))³`

For `Z = Z₀ ∪ (Z₁ ∪ Z₂)` and a self-dual `F` (`eF : F^∨ ≅ F`), so that `H²_c(F^∨ ⊗ F^∨)` and `H²_c(F ⊗ F)`
are `H²_c(F^∨ ⊗ F)`.

* **`card_H4c_le_char2`**.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory TensorProduct Polynomial

noncomputable section

namespace RamanujanPetersson.MomentB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.MomentA RamanujanPetersson.Lisse2D

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0)
  (Fq : Type) [Field Fq] [Fintype Fq] [Algebra Fq K] (ψ : AddChar Fq Λ)

include p hl hΛ in
/-- **`|H⁴_c(A², E)| ≤ (|Λ| · (Q · Q · Q^Q))³`** (`Z = Z₀ ∪ (Z₁ ∪ Z₂)`, characteristic 2, `F` self-dual). -/
theorem card_H4c_le_char2 (h2 : (2 : K) = 0) (F : EtSh Λ (A1 K)) (eF : dualSh F ≅ F) (N : ℕ)
    (E : EtSh Λ (An K 2))
    (hA : MomentAReduction K Λ E (Zp K 0 1 2 3 ∪ (Zp K 0 3 1 2 ∪ Zp K 0 2 1 3))
      (coefW Fq K Λ ψ (sgnN K (X ^ N)) (momM K Λ F) 4) 4 4)
    (hD : C4.FreeClosedStalks Λ (dualSh F ⊗ F)) [Finite ((A1.cpt K).Hc Λ Set.univ (dualSh F ⊗ F) 2)]
    (fA : (A1.cpt K).Hc Λ Set.univ (dualSh F ⊗ F) 2 →ₗ[Λ] Λ) (hfA : Function.Surjective fA) {Q : ℕ}
    (hQ : Nat.card ((A1.cpt K).Hc Λ Set.univ (dualSh F ⊗ F) 2) ≤ Nat.card Λ * Q) :
    Finite ((An.cpt K 2).Hc Λ Set.univ E 4) ∧
      Nat.card ((An.cpt K 2).Hc Λ Set.univ E 4) ≤
        (Nat.card Λ * (Q * Q * Q ^ Q)) *
          ((Nat.card Λ * (Q * Q * Q ^ Q)) * (Nat.card Λ * (Q * Q * Q ^ Q))) := by
  have hΛ' : ((l ^ m : ℕ) : Λ) = 0 := by
    simpa [nsmul_eq_mul] using hΛ 1
  have i21 : Finite ((A1.cpt K).Hc Λ Set.univ (momM K Λ F 2 ⊗ momM K Λ F 1) 2) :=
    ‹Finite ((A1.cpt K).Hc Λ Set.univ (dualSh F ⊗ F) 2)›
  have i30 : Finite ((A1.cpt K).Hc Λ Set.univ (momM K Λ F 3 ⊗ momM K Λ F 0) 2) :=
    ‹Finite ((A1.cpt K).Hc Λ Set.univ (dualSh F ⊗ F) 2)›
  have i31 : Finite ((A1.cpt K).Hc Λ Set.univ (momM K Λ F 3 ⊗ momM K Λ F 1) 2) :=
    ‹Finite ((A1.cpt K).Hc Λ Set.univ (dualSh F ⊗ F) 2)›
  have i20 : Finite ((A1.cpt K).Hc Λ Set.univ (momM K Λ F 2 ⊗ momM K Λ F 0) 2) :=
    ‹Finite ((A1.cpt K).Hc Λ Set.univ (dualSh F ⊗ F) 2)›
  have e32 : (A1.cpt K).Hc Λ Set.univ (dualSh F ⊗ F) 2 ≃ₗ[Λ]
      (A1.cpt K).Hc Λ Set.univ (momM K Λ F 3 ⊗ momM K Λ F 2) 2 :=
    hcIsoL Λ (A1.cpt K) (whiskerLeftIso (dualSh F) eF.symm) 2
  have e10 : (A1.cpt K).Hc Λ Set.univ (dualSh F ⊗ F) 2 ≃ₗ[Λ]
      (A1.cpt K).Hc Λ Set.univ (momM K Λ F 1 ⊗ momM K Λ F 0) 2 :=
    hcIsoL Λ (A1.cpt K) (whiskerRightIso eF F) 2
  have i32 : Finite ((A1.cpt K).Hc Λ Set.univ (momM K Λ F 3 ⊗ momM K Λ F 2) 2) :=
    Finite.of_equiv _ e32.toEquiv
  have i10 : Finite ((A1.cpt K).Hc Λ Set.univ (momM K Λ F 1 ⊗ momM K Λ F 0) 2) :=
    Finite.of_equiv _ e10.toEquiv
  have h10 : C4.FreeClosedStalks Λ (momM K Λ F 1 ⊗ momM K Λ F 0) :=
    EtCupA.freeClosedStalks_of_iso (whiskerRightIso eF F) hD
  have hZ0 := finite_hc4_Z0 K Λ p l hl m hΛ Fq ψ (momM K Λ F) h2 N h10
  have hZ1 := finite_hc4_Z1 K Λ p l hl m hΛ Fq ψ (momM K Λ F) N hD
  have hZ2 := finite_hc4_Z2 K Λ p l hl m hΛ Fq ψ (momM K Λ F) N hD
  have c0 := card_hc4_Z0_le K Λ p l hl m hΛ Fq ψ (momM K Λ F) h2 N h10
  have c1 := card_hc4_Z1_le K Λ p l hl m hΛ Fq ψ (momM K Λ F) N hD
  have c2 := card_hc4_Z2_le K Λ p l hl m hΛ Fq ψ (momM K Λ F) N hD
  have t0 := card_tensor_trace_le
    (A := (A1.cpt K).Hc Λ Set.univ (momM K Λ F 3 ⊗ momM K Λ F 2) 2)
    (B := (A1.cpt K).Hc Λ Set.univ (momM K Λ F 1 ⊗ momM K Λ F 0) 2)
    (fA ∘ₗ e32.symm.toLinearMap) (fA ∘ₗ e10.symm.toLinearMap)
    (hfA.comp e32.symm.surjective) (hfA.comp e10.symm.surjective)
    (by rw [← Nat.card_congr e32.toEquiv]; exact hQ) (by rw [← Nat.card_congr e10.toEquiv]; exact hQ)
  have t1 := card_tensor_trace_le
    (A := (A1.cpt K).Hc Λ Set.univ (momM K Λ F 2 ⊗ momM K Λ F 1) 2)
    (B := (A1.cpt K).Hc Λ Set.univ (momM K Λ F 3 ⊗ momM K Λ F 0) 2) fA fA hfA hfA hQ hQ
  have t2 := card_tensor_trace_le
    (A := (A1.cpt K).Hc Λ Set.univ (momM K Λ F 3 ⊗ momM K Λ F 1) 2)
    (B := (A1.cpt K).Hc Λ Set.univ (momM K Λ F 2 ⊗ momM K Λ F 0) 2) fA fA hfA hfA hQ hQ
  obtain ⟨hf, hc⟩ := upper_three (n := 3) hA (isClosed_Zp K _ _ _ _) (isClosed_Zp K _ _ _ _)
    (isClosed_Zp K _ _ _ _) (hc3_inter0 K l hl m hΛ' _) (hc3_inter12 K l hl m hΛ' _)
  exact ⟨hf, hc.trans (Nat.mul_le_mul (c0.trans t0)
    (Nat.mul_le_mul (c1.trans t1) (c2.trans t2)))⟩

end RamanujanPetersson.MomentB

end

end


