-- Prove2me | Definitions.hex_a2.hex_bc.Def_RPLib_FX_MoA_019
-- name    : RPLib_FX_MoA_019
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T05:22:40.242341+00:00
-- url     : https://prove2.me/theorems/a2bc30da-7f93-5d74-9787-2137b0edc352
-- title:
--   Katz's fourth-moment reduction, library file 019
-- statement:
--   File 019 of the library for Katz's fourth-moment reduction: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_MomentA_Rws`: S4-MomentA, file 26: the rows `G`, `Ḡ` pulled back to the tower model of `A²`
--   * `S4.Def_RP_MomentA_Mdt`: S4-MomentA, file 27: the data of the fourth moment
--   * `S4.Def_RP_MomentA_Mom`: S4-MomentA, file 28: **the fourth moment, reduced to the subvariety `V`** (Katz pp. 29-32)
--
--   **Formalization note.** One file of a library formalizing Katz's reduction of the fourth moment of his auxiliary sheaf (`momentIso`): for a lisse sheaf $\mathcal F$ on $\mathbb A^1$ over $\overline{\mathbb F}_q$ and $\mathcal G = R^1 \mathrm{pr}_!(\mathrm{pr}_T^*\mathcal F \otimes \mathcal L_\psi(T^N + aT + bT^e))$ on $\mathbb A^2$ (and $\overline{\mathcal G}$ the same with $\mathcal F^\vee$ and $-\psi$), $H^n_c(\mathbb A^2, \mathcal G \otimes \mathcal G \otimes \overline{\mathcal G} \otimes \overline{\mathcal G})$ is isomorphic to $H^n_c(\mathbb A^4, i_* i^* W)$ for the subvariety $V : T_0 + T_1 = T_2 + T_3, T_0^e + T_1^e = T_2^e + T_3^e$ of $\mathbb A^4$, by four Leray steps along $\mathbb A^6 \to \mathbb A^2$, a second Leray step along $\mathbb A^6 \to \mathbb A^4$ and Fourier orthogonality. It builds on the published libraries `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1_*`, `RPLib_FX_FourC_*`, `RPLib_FX_RkF_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132 (the fourth moment, pp. 29-32); P. Deligne, Cohomologie etale (SGA 4 1/2), Sommes trig.; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_4b.hex_24.Def_RPLib_FX_MoA_002
import Definitions.hex_b8.hex_73.Def_RPLib_FX_MoA_011
import Definitions.hex_2d.hex_b6.Def_RPLib_FX_MoA_014

/-!
# Katz's fourth-moment reduction, library file 019

Declarations of the formalization of Katz's reduction of the fourth moment of the auxiliary sheaf G on the
affine plane (momentIso): H^n_c(A^2, G (x) G (x) Gbar (x) Gbar) is isomorphic to H^n_c(A^4, i_* i^* W) for the
subvariety V of A^4, by four Leray steps along A^6 -> A^2, a second Leray step along A^6 -> A^4 and Fourier
orthogonality, re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_FourC_*, RPLib_FX_RkF_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_MomentA_Rws`: S4-MomentA, file 26: the rows `G`, `Ḡ` pulled back to the tower model of `A²`
* `S4.Def_RP_MomentA_Mdt`: S4-MomentA, file 27: the data of the fourth moment
* `S4.Def_RP_MomentA_Mom`: S4-MomentA, file 28: **the fourth moment, reduced to the subvariety `V`** (Katz pp. 29-32)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_MomentA_Rws =====
section

/-!
# S4-MomentA, file 26: the rows `G`, `Ḡ` pulled back to the tower model of `A²`

Along `a2Iso : A² ≅ Spec K[z₀, z₁]` (`z₀ ↦ T1A`, `z₁ ↦ T2A`):
* **`rowGIso`**: `a2^*(auxR F N e 1) ≅ R¹ pr_! famSh (famFn X^N X X^e T1A T2A) F`;
* **`rowGbIso`**: `a2^*(auxRbar F N e) ≅ R¹ pr_! famSh (famFn (-X^N) (-X) (-X^e) T1A T2A) F^∨`;
* the transported vanishing `rowG_van`, `rowGb_van` (`q ≠ 1`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial

noncomputable section

namespace RamanujanPetersson.MomentA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLpsi
  RamanujanPetersson.EtOrth RamanujanPetersson.AuxSheaf RamanujanPetersson.EtCupB
  RamanujanPetersson.EtFinite RamanujanPetersson.Lisse2D RamanujanPetersson.FourierA
  RamanujanPetersson.EtPD2B

section Fn

end Fn

section Rows

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (ψ : AddChar Fq Λ) (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime]
  (hl : (l : K) ≠ 0) (m : ℕ) (hΛ : ∀ x : Λ, (l ^ m) • x = 0) (N e : ℕ)

include p l hl m hΛ in
/-- **`G` on the tower model.** -/
def rowGIso (F : EtSh Λ (A1 K)) :
    (pull (a2Iso K).hom Λ).obj (auxR Fq K Λ ψ F N e 1) ≅
      ((A1.cptOver K (An.toSpecK K 2)).Rshriek Λ 1).obj
        (famSh Fq K Λ ψ (An.toSpecK K 2) (fnG K N e) F) :=
  bcFamRIso Fq K Λ ψ p l hl m hΛ (AnP.toSpecK K 2) (An.toSpecK K 2) (a2Iso K).hom (a2Iso_toSpecK K) 1
      (g2Fn K N e) F ≪≫ eqToIso (by rw [bc_g2Fn])

include p l hl m hΛ in
/-- **`Ḡ` on the tower model.** -/
def rowGbIso (F : EtSh Λ (A1 K)) :
    (pull (a2Iso K).hom Λ).obj (auxRbar Fq K Λ ψ F N e) ≅
      ((A1.cptOver K (An.toSpecK K 2)).Rshriek Λ 1).obj
        (famSh Fq K Λ ψ (An.toSpecK K 2) (fnGb K N e) (dualSh F)) :=
  bcFamRIso Fq K Λ ψ p l hl m hΛ (AnP.toSpecK K 2) (An.toSpecK K 2) (a2Iso K).hom (a2Iso_toSpecK K) 1
      (-(g2Fn K N e)) (dualSh F) ≪≫ eqToIso (by rw [bc_neg_g2Fn])

end Rows

end RamanujanPetersson.MomentA

end

end

-- ===== S4.Def_RP_MomentA_Mdt =====
section

/-!
# S4-MomentA, file 27: the data of the fourth moment

The four rows `G, G, Ḡ, Ḡ` as a family over the tower model of `A²`:
`momFn N e j = famFn (±T^N) (±T) (±T^e) T1A T2A` and `momM F j = F, F, F^∨, F^∨, ...`
(sign `+` for `j < 2`), with the hypotheses of the chain `chainK`:
`mom_hv` (rows only in degree 1), `mom_hG` (free stalks of the rows), `mom_hM` (free stalks of `M j`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial

noncomputable section

namespace RamanujanPetersson.MomentA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLpsi
  RamanujanPetersson.EtOrth RamanujanPetersson.AuxSheaf RamanujanPetersson.EtCupB
  RamanujanPetersson.EtCupA RamanujanPetersson.EtFinite RamanujanPetersson.Lisse2D
  RamanujanPetersson.FourierA RamanujanPetersson.EtPD2B RamanujanPetersson.EtPBC.C4

section Dat

end Dat

section Hyp

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (ψ : AddChar Fq Λ) (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0)
  (m : ℕ) (hΛ' : ((l ^ m : ℕ) : Λ) = 0)
  (F : EtSh Λ (A1 K)) (hF : IsLisseProj Λ F) (N e : ℕ) (hN : 1 < N) (he : e < N)
  (hpN : ¬ ringChar Fq ∣ N) (hψ : ∃ a, IsUnit (ψ a - 1)) (hFb : EtH2W.UpperTriv K F (N : ℚ))

include p hl hΛ' in
theorem mom_hG (r : ℕ) (hK : K4C Fq K Λ ψ F N e r) (hRG : FreeClosedStalks Λ (auxRbar Fq K Λ ψ F N e)) :
    ∀ k : ℕ, FreeClosedStalks Λ (rowG Fq K Λ ψ (momFn K N e) (momM K Λ F) k)
  | 0 => haveI := lft_a2 K
    freeClosedStalks_of_iso (rowGIso Fq K Λ ψ p l hl m (smul_eq_zero_of_cast hΛ') N e F)
      (freeClosedStalks_pull (AnP.toSpecK K 2) (a2Iso K).hom
        (freeClosed_auxR' Fq K Λ ψ p l hl m hΛ' F N e r hK))
  | 1 => haveI := lft_a2 K
    freeClosedStalks_of_iso (rowGIso Fq K Λ ψ p l hl m (smul_eq_zero_of_cast hΛ') N e F)
      (freeClosedStalks_pull (AnP.toSpecK K 2) (a2Iso K).hom
        (freeClosed_auxR' Fq K Λ ψ p l hl m hΛ' F N e r hK))
  | _ + 2 => haveI := lft_a2 K
    freeClosedStalks_of_iso (rowGbIso Fq K Λ ψ p l hl m (smul_eq_zero_of_cast hΛ') N e F)
      (freeClosedStalks_pull (AnP.toSpecK K 2) (a2Iso K).hom hRG)

end Hyp

end RamanujanPetersson.MomentA

end

end

-- ===== S4.Def_RP_MomentA_Mom =====
section

/-!
# S4-MomentA, file 28: **the fourth moment, reduced to the subvariety `V`** (Katz pp. 29-32)

**`momentIso`**: `H^n_c(A², G ⊗ G ⊗ Ḡ ⊗ Ḡ) ≅ H^n_c(A⁴, iV_* iV^*(L_ψ(Σ ±T_j^N) ⊗ ⊗_j T_j^* M_j))`
for `G = auxR F N e 1`, `Ḡ = auxRbar F N e` (pulled back along `a2Iso`), where `iV : V ⟶ A⁴` is
the closed subscheme `T₀ + T₁ = T₂ + T₃`, `T₀^e + T₁^e = T₂^e + T₃^e`
(`anSum (sgnN X) 4 = anSum (sgnN X^e) 4 = 0`): Leray along `A⁶ ⟶ A²` (four steps), the
second Leray along `A⁶ ⟶ A⁴` and Fourier orthogonality `H^*_c(A², L_ψ(αa + βb)) = 0` for
`(α, β) ≠ 0`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial

noncomputable section

namespace RamanujanPetersson.MomentA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLpsi
  RamanujanPetersson.EtOrth RamanujanPetersson.AuxSheaf RamanujanPetersson.EtCupB
  RamanujanPetersson.EtCupA RamanujanPetersson.EtFinite RamanujanPetersson.Lisse2D
  RamanujanPetersson.FourierA RamanujanPetersson.EtPD2B RamanujanPetersson.EtPBC.C4

section Mom

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (ψ : AddChar Fq Λ) (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0)
  (m : ℕ) (hΛ' : ((l ^ m : ℕ) : Λ) = 0)
  (F : EtSh Λ (A1 K)) (N e : ℕ)

include p l hl m hΛ' in
/-- The coefficient sheaf on `A²` in the form of the chain. -/
def momShIso :
    (pull (a2Iso K).hom Λ).obj (((auxR Fq K Λ ψ F N e 1 ⊗ auxR Fq K Λ ψ F N e 1) ⊗
        auxRbar Fq K Λ ψ F N e) ⊗ auxRbar Fq K Λ ψ F N e) ≅
      (pull (ovP (An.cpt K 2) 0) Λ).obj (proG Fq K Λ ψ (momFn K N e) (momM K Λ F) 4 ⊗
        unitSh Λ (An K 2)) ⊗ ovW Fq Λ ψ (An.cpt K 2) (momFn K N e) (momM K Λ F) 0 :=
  pullTensIsoGen Λ (a2Iso K).hom _ _ ≪≫
    tensorIso (pullTensIsoGen Λ (a2Iso K).hom _ _ ≪≫
      tensorIso (pullTensIsoGen Λ (a2Iso K).hom _ _ ≪≫
        tensorIso (rowGIso Fq K Λ ψ p l hl m (smul_eq_zero_of_cast hΛ') N e F)
          (rowGIso Fq K Λ ψ p l hl m (smul_eq_zero_of_cast hΛ') N e F))
        (rowGbIso Fq K Λ ψ p l hl m (smul_eq_zero_of_cast hΛ') N e F))
      (rowGbIso Fq K Λ ψ p l hl m (smul_eq_zero_of_cast hΛ') N e F) ≪≫
    whiskerRightIso (whiskerRightIso (whiskerRightIso (λ_ _).symm _) _) _ ≪≫
    (ρ_ (proG Fq K Λ ψ (momFn K N e) (momM K Λ F) 4)).symm ≪≫
    ((EtLeray.pullIdIso Λ (An K 2)).app _).symm ≪≫ (ρ_ _).symm

end Mom

end RamanujanPetersson.MomentA

end

end


