-- Prove2me | Definitions.hex_f1.hex_1c.Def_RPLib_FX_MoB_013
-- name    : RPLib_FX_MoB_013
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T14:30:12.289228+00:00
-- url     : https://prove2.me/theorems/f11c22b2-bfc4-55fa-b328-3bed6b5a3355
-- title:
--   Katz's fourth-moment reduction, library file 013
-- statement:
--   File 013 of the library for Katz's fourth-moment reduction: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_MomentB_Vb`: S4-MomentB, item 6b (B1): the stalk of `R^q f_! K₁` at the point of `Spec K` is `H^q_c(A¹, K₁)`
--
--   **Formalization note.** One file of a library formalizing Katz's bound on the fourth moment of the monodromy of his auxiliary sheaf (M4 <= 2 in odd characteristic, M4 <= 3 in characteristic 2), from his reduction of the fourth moment (`momentIso`): for a lisse sheaf $\mathcal F$ on $\mathbb A^1$ over $\overline{\mathbb F}_q$ and $\mathcal G = R^1 \mathrm{pr}_!(\mathrm{pr}_T^*\mathcal F \otimes \mathcal L_\psi(T^N + aT + bT^e))$ on $\mathbb A^2$ (and $\overline{\mathcal G}$ the same with $\mathcal F^\vee$ and $-\psi$), $H^n_c(\mathbb A^2, \mathcal G \otimes \mathcal G \otimes \overline{\mathcal G} \otimes \overline{\mathcal G})$ is isomorphic to $H^n_c(\mathbb A^4, i_* i^* W)$ for the subvariety $V : T_0 + T_1 = T_2 + T_3, T_0^e + T_1^e = T_2^e + T_3^e$ of $\mathbb A^4$, by four Leray steps along $\mathbb A^6 \to \mathbb A^2$, a second Leray step along $\mathbb A^6 \to \mathbb A^4$ and Fourier orthogonality. It builds on the published libraries `RPLib_FX_MoA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1_*`, `RPLib_FX_FourC_*`, `RPLib_FX_RkF_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132 (the fourth moment, pp. 29-35); P. Deligne, Cohomologie etale (SGA 4 1/2), Sommes trig.; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_fa.hex_1b.Def_RPLib_FX_Lisse2D_068

/-!
# Katz's fourth-moment bound, library file 013

Declarations of the formalization of Katz's upper bound for the fourth moment M4 of the geometric monodromy of
the auxiliary sheaf G on the affine plane (M4 <= 2 in odd characteristic, M4 <= 3 in characteristic 2) from the
moment reduction (momentIso), excision, Kunneth on A^2 and the H^2_c(A^1, End F) bound, re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_MoA_*, RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_FourC_*, RPLib_FX_RkF_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_MomentB_Vb`: S4-MomentB, item 6b (B1): the stalk of `R^q f_! K₁` at the point of `Spec K` is `H^q_c(A¹, K₁)`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_MomentB_Vb =====
section

/-!
# S4-MomentB, item 6b (B1): the stalk of `R^q f_! K₁` at the point of `Spec K` is `H^q_c(A¹, K₁)`

* **`stalkRshriekA1L`**: `((R^q f_! K₁)_η) ≃ₗ[Λ] H^q_c(A¹_K, K₁)` (base change along `𝟙`, then `rshriekStalkA1L`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.MomentB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtLeray

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

include p hl hΛ in
/-- **`(R^q f_! K₁)_η ≃ₗ[Λ] H^q_c(A¹_K, K₁)`** at the point of `Spec K`. -/
def stalkRshriekA1L (K1 : EtSh Λ (A1 K)) (q : ℕ) :
    ToType (((geomPtAt (C1.specPt K)).stalkF Λ).obj (((A1.cpt K).Rshriek Λ q).obj K1)) ≃ₗ[Λ]
      (A1.cpt K).Hc Λ Set.univ K1 q := by
  haveI : IsIso ((geomPtAt (C1.specPt K)).pt ≫ 𝟙 (Spec (CommRingCat.of K))) := by
    rw [Category.comp_id]; infer_instance
  haveI : LocallyOfFiniteType (𝟙 (Spec (CommRingCat.of K)) ≫ 𝟙 (Spec (CommRingCat.of K))) := by
    rw [Category.comp_id]; infer_instance
  have e1 := ((pullIdIso Λ _).app (((A1.cpt K).Rshriek Λ q).obj K1)).symm ≪≫
    C3.bcIsoBC K Λ p l hl m hΛ (𝟙 _) (𝟙 _) (A1.cpt K) (C2.isTower_A1 K) q K1
  exact (((geomPtAt (C1.specPt K)).stalkF Λ).mapIso e1).toLinearEquiv.trans
    ((Lisse2D.rshriekStalkA1L K Λ p l hl m hΛ (𝟙 _) (geomPtAt (C1.specPt K)) _ q).trans
      (Lisse2D.hcIsoL Λ (A1.cpt K)
        ((pullCompIso Λ _ _).symm.app K1 ≪≫ (pullCongr Λ (EtOrth.fibSec_fst K _ _)).app K1 ≪≫
          (pullIdIso Λ _).app K1) q))

end RamanujanPetersson.MomentB

end

end


