-- Prove2me | Definitions.hex_98.hex_82.Def_RPLib_FX_MoB_022
-- name    : RPLib_FX_MoB_022
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T15:33:02.37013+00:00
-- url     : https://prove2.me/theorems/98826da7-7790-52a5-b81f-ec0e7e521f17
-- title:
--   Katz's fourth-moment reduction, library file 022
-- statement:
--   File 022 of the library for Katz's fourth-moment reduction: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_MomentB_Fn`: S4-MomentB, item 6b (B5): finiteness of `H⁴_c` of the planes
--
--   **Formalization note.** One file of a library formalizing Katz's bound on the fourth moment of the monodromy of his auxiliary sheaf (M4 <= 2 in odd characteristic, M4 <= 3 in characteristic 2), from his reduction of the fourth moment (`momentIso`): for a lisse sheaf $\mathcal F$ on $\mathbb A^1$ over $\overline{\mathbb F}_q$ and $\mathcal G = R^1 \mathrm{pr}_!(\mathrm{pr}_T^*\mathcal F \otimes \mathcal L_\psi(T^N + aT + bT^e))$ on $\mathbb A^2$ (and $\overline{\mathcal G}$ the same with $\mathcal F^\vee$ and $-\psi$), $H^n_c(\mathbb A^2, \mathcal G \otimes \mathcal G \otimes \overline{\mathcal G} \otimes \overline{\mathcal G})$ is isomorphic to $H^n_c(\mathbb A^4, i_* i^* W)$ for the subvariety $V : T_0 + T_1 = T_2 + T_3, T_0^e + T_1^e = T_2^e + T_3^e$ of $\mathbb A^4$, by four Leray steps along $\mathbb A^6 \to \mathbb A^2$, a second Leray step along $\mathbb A^6 \to \mathbb A^4$ and Fourier orthogonality. It builds on the published libraries `RPLib_FX_MoA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1_*`, `RPLib_FX_FourC_*`, `RPLib_FX_RkF_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132 (the fourth moment, pp. 29-35); P. Deligne, Cohomologie etale (SGA 4 1/2), Sommes trig.; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_9e.hex_7d.Def_RPLib_FX_MoB_016

/-!
# Katz's fourth-moment bound, library file 022

Declarations of the formalization of Katz's upper bound for the fourth moment M4 of the geometric monodromy of
the auxiliary sheaf G on the affine plane (M4 <= 2 in odd characteristic, M4 <= 3 in characteristic 2) from the
moment reduction (momentIso), excision, Kunneth on A^2 and the H^2_c(A^1, End F) bound, re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_MoA_*, RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_FourC_*, RPLib_FX_RkF_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_MomentB_Fn`: S4-MomentB, item 6b (B5): finiteness of `H⁴_c` of the planes
-/

set_option autoImplicit false

-- ===== S4.Def_RP_MomentB_Fn =====
section

/-!
# S4-MomentB, item 6b (B5): finiteness of `H⁴_c` of the planes

The surjection of `Ew.ewMap_surjective` gives finiteness along the same chain as the counts of
`Ew2.card_hc2_pullTens_le`, `Kb.card_hc4_boxT_le` and `Pl.card_hc4_Z1_le`.

* `finite_hc2_pullTens`, **`finite_hc4_boxT`** (the planes: `Fn2`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory TensorProduct Polynomial

noncomputable section

namespace RamanujanPetersson.MomentB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtH2C
  RamanujanPetersson.EtPBC RamanujanPetersson.MomentA

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

omit [IsNoetherianRing Λ] [Finite Λ] in
include hl hΛ in
theorem finite_hc2_pullTens (K2 : EtSh Λ (An K 1)) (hK2 : C4.FreeClosedStalks Λ K2)
    (R : EtSh Λ (Spec (CommRingCat.of K)))
    [Module.Finite Λ (((geomPtAt (C1.specPt K)).stalkF Λ).obj R)]
    [Finite ((((geomPtAt (C1.specPt K)).stalkF Λ).obj R) ⊗[Λ]
      (An.cpt K 1).Hc Λ Set.univ (unitSh Λ (An K 1) ⊗ K2) 2)] :
    Finite ((An.cpt K 1).Hc Λ Set.univ ((pull (An.toSpecK K 1) Λ).obj R ⊗ K2) 2) := by
  have e := hcIso Λ (An.cpt K 1)
    (whiskerRightIso ((pull (An.toSpecK K 1) Λ).mapIso (specConstIso K Λ R) ≪≫
      pullConst Λ (An.toSpecK K 1) _) K2) 2
  haveI : Finite ((((geomPtAt (C1.specPt K)).stalkF Λ).obj R) ⊗[Λ]
      (hc2T K Λ l hl m hΛ K2 hK2).obj (ModuleCat.of Λ Λ)) := by assumption
  have h : Finite ((hc2T K Λ l hl m hΛ K2 hK2).obj (((geomPtAt (C1.specPt K)).stalkF Λ).obj R)) :=
    Finite.of_surjective _ (ewMap_surjective _ _)
  exact @Finite.of_equiv _ _ h e.symm.toEquiv

end RamanujanPetersson.MomentB

end

end


