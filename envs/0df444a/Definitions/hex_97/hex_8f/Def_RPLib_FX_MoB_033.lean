-- Prove2me | Definitions.hex_97.hex_8f.Def_RPLib_FX_MoB_033
-- name    : RPLib_FX_MoB_033
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T16:53:01.262396+00:00
-- url     : https://prove2.me/theorems/978fa44b-0db4-5e84-8e88-a6a0c582b011
-- title:
--   Katz's fourth-moment reduction, library file 033
-- statement:
--   File 033 of the library for Katz's fourth-moment reduction: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_MomentB_Fn2`: S4-MomentB, item 6b (B5): finiteness of `H⁴_c` of the planes, part 2
--   * `S4.Def_RP_MomentB_Pl0`: S4-MomentB, item 6b (B6, characteristic 2): the bound on the plane `Z₀ = {(a,a,b,b)}`
--
--   **Formalization note.** One file of a library formalizing Katz's bound on the fourth moment of the monodromy of his auxiliary sheaf (M4 <= 2 in odd characteristic, M4 <= 3 in characteristic 2), from his reduction of the fourth moment (`momentIso`): for a lisse sheaf $\mathcal F$ on $\mathbb A^1$ over $\overline{\mathbb F}_q$ and $\mathcal G = R^1 \mathrm{pr}_!(\mathrm{pr}_T^*\mathcal F \otimes \mathcal L_\psi(T^N + aT + bT^e))$ on $\mathbb A^2$ (and $\overline{\mathcal G}$ the same with $\mathcal F^\vee$ and $-\psi$), $H^n_c(\mathbb A^2, \mathcal G \otimes \mathcal G \otimes \overline{\mathcal G} \otimes \overline{\mathcal G})$ is isomorphic to $H^n_c(\mathbb A^4, i_* i^* W)$ for the subvariety $V : T_0 + T_1 = T_2 + T_3, T_0^e + T_1^e = T_2^e + T_3^e$ of $\mathbb A^4$, by four Leray steps along $\mathbb A^6 \to \mathbb A^2$, a second Leray step along $\mathbb A^6 \to \mathbb A^4$ and Fourier orthogonality. It builds on the published libraries `RPLib_FX_MoA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1_*`, `RPLib_FX_FourC_*`, `RPLib_FX_RkF_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132 (the fourth moment, pp. 29-35); P. Deligne, Cohomologie etale (SGA 4 1/2), Sommes trig.; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_f1.hex_1c.Def_RPLib_FX_MoB_013
import Definitions.hex_d8.hex_6e.Def_RPLib_FX_MoB_014
import Definitions.hex_78.hex_36.Def_RPLib_FX_MoB_023
import Definitions.hex_e4.hex_a2.Def_RPLib_FX_MoB_024
import Definitions.hex_58.hex_bf.Def_RPLib_FX_MoB_030

/-!
# Katz's fourth-moment bound, library file 033

Declarations of the formalization of Katz's upper bound for the fourth moment M4 of the geometric monodromy of
the auxiliary sheaf G on the affine plane (M4 <= 2 in odd characteristic, M4 <= 3 in characteristic 2) from the
moment reduction (momentIso), excision, Kunneth on A^2 and the H^2_c(A^1, End F) bound, re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_MoA_*, RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_FourC_*, RPLib_FX_RkF_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_MomentB_Fn2`: S4-MomentB, item 6b (B5): finiteness of `H⁴_c` of the planes, part 2
* `S4.Def_RP_MomentB_Pl0`: S4-MomentB, item 6b (B6, characteristic 2): the bound on the plane `Z₀ = {(a,a,b,b)}`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_MomentB_Fn2 =====
section

/-!
# S4-MomentB, item 6b (B5): finiteness of `H⁴_c` of the planes, part 2

* `finite_hc4_boxT_A1`; **`finite_hc4_Z1`**, **`finite_hc4_Z2`** (same arguments as `Pl.card_hc4_Z1_le`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory TensorProduct Polynomial

noncomputable section

namespace RamanujanPetersson.MomentB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.MomentA

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

include p hl hΛ in
theorem finite_hc4_boxT_A1 (K1 G2 : EtSh Λ (A1 K)) (hG2 : C4.FreeClosedStalks Λ G2)
    [Finite ((A1.cpt K).Hc Λ Set.univ K1 2)] [Finite ((A1.cpt K).Hc Λ Set.univ G2 2)] :
    Finite ((An.cpt K 2).Hc Λ Set.univ
        (C4.boxT Λ (f1 := A1.toSpecK K) (f2 := An.toSpecK K 1) K1 ((pull (anFst K 0) Λ).obj G2)) 4) := by
  haveI : LocallyOfFiniteType (anFst K 0 ≫ A1.toSpecK K) := by
    rw [anFst_toSpecK]; infer_instance
  have hK2 : C4.FreeClosedStalks Λ ((pull (anFst K 0) Λ).obj G2) :=
    EtCupA.freeClosedStalks_pull (A1.toSpecK K) (anFst K 0) hG2
  have eV := stalkRshriekA1L K Λ p l hl m hΛ K1 2
  have eH := hcAn1PullL K Λ G2 2
  haveI : Finite (ToType (((geomPtAt (C1.specPt K)).stalkF Λ).obj (((A1.cpt K).Rshriek Λ 2).obj K1))) :=
    Finite.of_equiv _ eV.symm.toEquiv
  have : Module.Finite Λ (((geomPtAt (C1.specPt K)).stalkF Λ).obj (((A1.cpt K).Rshriek Λ 2).obj K1)) :=
    Module.Finite.of_finite
  have : Module.Finite Λ ((A1.cpt K).Hc Λ Set.univ K1 2) := Module.Finite.of_finite
  have : Module.Finite Λ ((A1.cpt K).Hc Λ Set.univ G2 2) := Module.Finite.of_finite
  have eT := TensorProduct.congr eV eH
  haveI : Finite ((A1.cpt K).Hc Λ Set.univ K1 2 ⊗[Λ] (A1.cpt K).Hc Λ Set.univ G2 2) :=
    Module.finite_of_finite Λ
  haveI : Finite ((((geomPtAt (C1.specPt K)).stalkF Λ).obj (((A1.cpt K).Rshriek Λ 2).obj K1)) ⊗[Λ]
      (An.cpt K 1).Hc Λ Set.univ (unitSh Λ (An K 1) ⊗ (pull (anFst K 0) Λ).obj G2) 2) :=
    Finite.of_equiv _ eT.symm.toEquiv
  exact finite_hc4_boxT K Λ p l hl m hΛ K1 _ hK2

variable (Fq : Type) [Field Fq] [Fintype Fq] [Algebra Fq K] (ψ : AddChar Fq Λ) (M : ℕ → EtSh Λ (A1 K))

include p hl hΛ in
theorem finite_hc4_Z1 (N : ℕ) (h30 : C4.FreeClosedStalks Λ (M 3 ⊗ M 0))
    [Finite ((A1.cpt K).Hc Λ Set.univ (M 2 ⊗ M 1) 2)] [Finite ((A1.cpt K).Hc Λ Set.univ (M 3 ⊗ M 0) 2)] :
    Finite ((An.cpt K 4).Hc Λ (Zp K 0 3 1 2) (coefW Fq K Λ ψ (sgnN K (X ^ N)) M 4) 4) := by
  rw [← range_sig1]
  have e := (hcPlane K Λ p l hl m hΛ (s21 K) (addC_proj K 2 _ _) (s30 K) (addC_proj K 3 _ _) _ 4).trans
    (hcIso Λ (An.cpt K 2) (sig1CoefIso Fq K Λ ψ M N) 4)
  haveI := finite_hc4_boxT_A1 K Λ p l hl m hΛ (M 2 ⊗ M 1) (M 3 ⊗ M 0) h30
  exact Finite.of_equiv _ e.symm.toEquiv

include p hl hΛ in
theorem finite_hc4_Z2 (N : ℕ) (h20 : C4.FreeClosedStalks Λ (M 2 ⊗ M 0))
    [Finite ((A1.cpt K).Hc Λ Set.univ (M 3 ⊗ M 1) 2)] [Finite ((A1.cpt K).Hc Λ Set.univ (M 2 ⊗ M 0) 2)] :
    Finite ((An.cpt K 4).Hc Λ (Zp K 0 2 1 3) (coefW Fq K Λ ψ (sgnN K (X ^ N)) M 4) 4) := by
  rw [← range_sig2]
  have e := (hcPlane K Λ p l hl m hΛ (s20 K) (addC_proj K 2 _ _) (s31 K) (addC_proj K 3 _ _) _ 4).trans
    (hcIso Λ (An.cpt K 2) (sig2CoefIso Fq K Λ ψ M N) 4)
  haveI := finite_hc4_boxT_A1 K Λ p l hl m hΛ (M 3 ⊗ M 1) (M 2 ⊗ M 0) h20
  exact Finite.of_equiv _ e.symm.toEquiv

end RamanujanPetersson.MomentB

end

end

-- ===== S4.Def_RP_MomentB_Pl0 =====
section

/-!
# S4-MomentB, item 6b (B6, characteristic 2): the bound on the plane `Z₀ = {(a,a,b,b)}`

* **`card_hc4_Z0_le`**: `|H⁴_c(Z₀, W)| ≤ |H²_c(A¹, M₃ ⊗ M₂) ⊗ H²_c(A¹, M₁ ⊗ M₀)|`;
* **`finite_hc4_Z0`**.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory TensorProduct Polynomial

noncomputable section

namespace RamanujanPetersson.MomentB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.MomentA

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

variable (Fq : Type) [Field Fq] [Fintype Fq] [Algebra Fq K] (ψ : AddChar Fq Λ) (M : ℕ → EtSh Λ (A1 K))

include p hl hΛ in
theorem finite_hc4_Z0 (h2 : (2 : K) = 0) (N : ℕ) (h10 : C4.FreeClosedStalks Λ (M 1 ⊗ M 0))
    [Finite ((A1.cpt K).Hc Λ Set.univ (M 3 ⊗ M 2) 2)] [Finite ((A1.cpt K).Hc Λ Set.univ (M 1 ⊗ M 0) 2)] :
    Finite ((An.cpt K 4).Hc Λ (Zp K 0 1 2 3) (coefW Fq K Λ ψ (sgnN K (X ^ N)) M 4) 4) := by
  rw [← range_sig0]
  have e := (hcPlane0 K Λ p l hl m hΛ _ 4).trans
    (hcIso Λ (An.cpt K 2) (sig0CoefIso Fq K Λ ψ M h2 N) 4)
  haveI := finite_hc4_boxT_A1 K Λ p l hl m hΛ (M 3 ⊗ M 2) (M 1 ⊗ M 0) h10
  exact Finite.of_equiv _ e.symm.toEquiv

end RamanujanPetersson.MomentB

end

end


