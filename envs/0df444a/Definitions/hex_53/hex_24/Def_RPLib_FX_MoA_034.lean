-- Prove2me | Definitions.hex_53.hex_24.Def_RPLib_FX_MoA_034
-- name    : RPLib_FX_MoA_034
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T09:04:27.913488+00:00
-- url     : https://prove2.me/theorems/5324a188-a476-5a54-8083-ea85398ad932
-- title:
--   Katz's fourth-moment reduction, library file 034
-- statement:
--   File 034 of the library for Katz's fourth-moment reduction: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_MomentA_Mom`: S4-MomentA, file 28: **the fourth moment, reduced to the subvariety `V`** (Katz pp. 29-32)
--
--   **Formalization note.** One file of a library formalizing Katz's reduction of the fourth moment of his auxiliary sheaf (`momentIso`): for a lisse sheaf $\mathcal F$ on $\mathbb A^1$ over $\overline{\mathbb F}_q$ and $\mathcal G = R^1 \mathrm{pr}_!(\mathrm{pr}_T^*\mathcal F \otimes \mathcal L_\psi(T^N + aT + bT^e))$ on $\mathbb A^2$ (and $\overline{\mathcal G}$ the same with $\mathcal F^\vee$ and $-\psi$), $H^n_c(\mathbb A^2, \mathcal G \otimes \mathcal G \otimes \overline{\mathcal G} \otimes \overline{\mathcal G})$ is isomorphic to $H^n_c(\mathbb A^4, i_* i^* W)$ for the subvariety $V : T_0 + T_1 = T_2 + T_3, T_0^e + T_1^e = T_2^e + T_3^e$ of $\mathbb A^4$, by four Leray steps along $\mathbb A^6 \to \mathbb A^2$, a second Leray step along $\mathbb A^6 \to \mathbb A^4$ and Fourier orthogonality. It builds on the published libraries `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1_*`, `RPLib_FX_FourC_*`, `RPLib_FX_RkF_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132 (the fourth moment, pp. 29-32); P. Deligne, Cohomologie etale (SGA 4 1/2), Sommes trig.; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_a2.hex_bc.Def_RPLib_FX_MoA_019
import Definitions.hex_f3.hex_96.Def_RPLib_FX_MoA_030
import Definitions.hex_46.hex_31.Def_RPLib_FX_MoA_033

/-!
# Katz's fourth-moment reduction, library file 034

Declarations of the formalization of Katz's reduction of the fourth moment of the auxiliary sheaf G on the
affine plane (momentIso): H^n_c(A^2, G (x) G (x) Gbar (x) Gbar) is isomorphic to H^n_c(A^4, i_* i^* W) for the
subvariety V of A^4, by four Leray steps along A^6 -> A^2, a second Leray step along A^6 -> A^4 and Fourier
orthogonality, re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_FourC_*, RPLib_FX_RkF_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_MomentA_Mom`: S4-MomentA, file 28: **the fourth moment, reduced to the subvariety `V`** (Katz pp. 29-32)
-/

set_option autoImplicit false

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

variable (hF : IsLisseProj Λ F) (hN : 1 < N) (he : e < N)
  (hpN : ¬ ringChar Fq ∣ N) (hψ : ∃ a, IsUnit (ψ a - 1)) (hFb : EtH2W.UpperTriv K F (N : ℚ))
  (r : ℕ) (hK : K4C Fq K Λ ψ F N e r) (hRG : FreeClosedStalks Λ (auxRbar Fq K Λ ψ F N e))
  {V : Scheme.{0}} [IsNoetherian V] (iV : V ⟶ An K 4) [IsClosedImmersion iV]
  [LocallyOfFiniteType (iV ≫ An.toSpecK K 4)] (hV1 : iV.appTop.hom (anSum K (sgnN K X) 4) = 0)
  (hV2 : iV.appTop.hom (anSum K (sgnN K (X ^ e)) 4) = 0)
  (hV : ∀ x : An K 4, IsClosed ({x} : Set (An K 4)) → x ∉ Set.range iV →
    x ∈ (An K 4).basicOpen (anSum K (sgnN K X) 4) ∨ x ∈ (An K 4).basicOpen (anSum K (sgnN K (X ^ e)) 4))

include hF hN he hpN hψ hFb hK hRG hV1 hV2 hV in
/-- **The fourth moment of `G`, reduced to `V`** (as bundled `Λ`-modules). -/
def momentIso (n : ℕ) :
    hcMod (An.cpt K 2) ((pull (a2Iso K).hom Λ).obj (((auxR Fq K Λ ψ F N e 1 ⊗ auxR Fq K Λ ψ F N e 1) ⊗
        auxRbar Fq K Λ ψ F N e) ⊗ auxRbar Fq K Λ ψ F N e)) n ≅
      hcMod (An.cpt K 4) ((push iV Λ).obj ((pull iV Λ).obj
        (coefW Fq K Λ ψ (sgnN K (X ^ N)) (momM K Λ F) 4))) n :=
  haveI := (EtLeray.anZ_noeth_loft K 2).1
  haveI := (EtLeray.anZ_noeth_loft K 2).2
  hcModIso (An.cpt K 2) (momShIso Fq K Λ ψ p l hl m hΛ' F N e) n ≪≫
    chainK Fq K Λ ψ p l hl m (smul_eq_zero_of_cast hΛ') (An.cpt K 2) (momFn K N e) (momM K Λ F)
      (mom_hM K Λ F hF) (mom_hG Fq K Λ ψ p l hl m hΛ' F N e r hK hRG)
      (mom_hv Fq K Λ ψ p l hl m hΛ' F hF N e hN he hpN hψ hFb) 4 (unitSh Λ (An K 2))
      (freeClosedStalks_unitSh _) n ≪≫
    hcModIso (ovCpt (An.cpt K 2) 4)
      (whiskerRightIso (EtPBC.EtMV.pullUnit Λ (ovP (An.cpt K 2) 4)).symm _ ≪≫ λ_ _) (n + 4) ≪≫
    orthIso Fq K Λ ψ p l hl m (smul_eq_zero_of_cast hΛ') hψ (sgnN K (X ^ N)) (sgnN K X)
      (sgnN K (X ^ e)) (momM K Λ F) (mom_hM K Λ F hF) iV hV1 hV2 hV n

end Mom

end RamanujanPetersson.MomentA

end

end


