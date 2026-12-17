-- Prove2me | Definitions.hex_f6.hex_e9.Def_RPLib_FX_MoA_013
-- name    : RPLib_FX_MoA_013
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T04:54:48.767711+00:00
-- url     : https://prove2.me/theorems/f6e90eef-f59a-5adb-8d83-0ef75db455e1
-- title:
--   Katz's fourth-moment reduction, library file 013
-- statement:
--   File 013 of the library for Katz's fourth-moment reduction: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtPBC_C3_AnInd`: S4-EtPBC-C3, part 11: `R^q (A^(n+1)_K ⟶ Spec K)_! Λ`
--   * `S4.Def_RP_EtPBC_C3_AnS`: S4-EtPBC-C3, part 12: `R^q pr_!` for `pr : A^(n+1)_S ⟶ S`
--   * `S4.Def_RP_MomentA_Mdt`: S4-MomentA, file 27: the data of the fourth moment
--
--   **Formalization note.** One file of a library formalizing Katz's reduction of the fourth moment of his auxiliary sheaf (`momentIso`): for a lisse sheaf $\mathcal F$ on $\mathbb A^1$ over $\overline{\mathbb F}_q$ and $\mathcal G = R^1 \mathrm{pr}_!(\mathrm{pr}_T^*\mathcal F \otimes \mathcal L_\psi(T^N + aT + bT^e))$ on $\mathbb A^2$ (and $\overline{\mathcal G}$ the same with $\mathcal F^\vee$ and $-\psi$), $H^n_c(\mathbb A^2, \mathcal G \otimes \mathcal G \otimes \overline{\mathcal G} \otimes \overline{\mathcal G})$ is isomorphic to $H^n_c(\mathbb A^4, i_* i^* W)$ for the subvariety $V : T_0 + T_1 = T_2 + T_3, T_0^e + T_1^e = T_2^e + T_3^e$ of $\mathbb A^4$, by four Leray steps along $\mathbb A^6 \to \mathbb A^2$, a second Leray step along $\mathbb A^6 \to \mathbb A^4$ and Fourier orthogonality. It builds on the published libraries `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1_*`, `RPLib_FX_FourC_*`, `RPLib_FX_RkF_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132 (the fourth moment, pp. 29-32); P. Deligne, Cohomologie etale (SGA 4 1/2), Sommes trig.; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_aa.hex_73.Def_RPLib_FX_EtCupB_002
import Definitions.hex_51.hex_8a.Def_RPLib_FX_EtCupB_003
import Definitions.hex_34.hex_72.Def_RPLib_FX_MoA_004
import Definitions.hex_07.hex_90.Def_RPLib_FX_MoA_006

/-!
# Katz's fourth-moment reduction, library file 013

Declarations of the formalization of Katz's reduction of the fourth moment of the auxiliary sheaf G on the
affine plane (momentIso): H^n_c(A^2, G (x) G (x) Gbar (x) Gbar) is isomorphic to H^n_c(A^4, i_* i^* W) for the
subvariety V of A^4, by four Leray steps along A^6 -> A^2, a second Leray step along A^6 -> A^4 and Fourier
orthogonality, re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_FourC_*, RPLib_FX_RkF_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtPBC_C3_AnInd`: S4-EtPBC-C3, part 11: `R^q (A^(n+1)_K ⟶ Spec K)_! Λ`
* `S4.Def_RP_EtPBC_C3_AnS`: S4-EtPBC-C3, part 12: `R^q pr_!` for `pr : A^(n+1)_S ⟶ S`
* `S4.Def_RP_MomentA_Mdt`: S4-MomentA, file 27: the data of the fourth moment
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtPBC_C3_AnInd =====
section

/-!
# S4-EtPBC-C3, part 11: `R^q (A^(n+1)_K ⟶ Spec K)_! Λ`

By induction through the relative one-row Leray isomorphism `anRelIso` of `S4-EtLeray` (fibres of
`An.projCpt K n = A1.cptOver K (An.toSpecK K n)`: `A1.isZero_rshriek_unit`, `A1.rUnit`), starting from `an1RIso`:

* **`An.isZero_rshriek`**: `R^q pr_! Λ = 0` for `q ≠ 2n + 2` (`pr : A^(n+1)_K ⟶ Spec K`);
* **`An.rTrK n`**: `R^(2n+2) pr_! Λ ≅ Λ`; **`An.rTrTwK n`**: `R^(2n+2) pr_! Λ(n+1) ≅ Λ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPBC.C3

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtLeray

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

/-- **`R^(2n+2) (A^(n+1)_K ⟶ Spec K)_! Λ ≅ Λ`.** -/
def An.rTrK : (n : ℕ) →
    ((An.cpt K (n + 1)).Rshriek Λ (2 * n + 2)).obj (unitSh Λ (An K (n + 1))) ≅ unitSh Λ (Spec (CommRingCat.of K))
  | 0 => an1RIso K Λ 2 _ ≪≫ An.rProj K Λ p l hl m hΛ 0
  | n + 1 => anRelIso K Λ p l hl m hΛ (n + 1) _ 2
      (fun q' hq' => An.isZero_rshriek_proj K Λ p l hl m hΛ (n + 1) q' hq') (2 * n + 2) ≪≫
      ((An.cpt K (n + 1)).Rshriek Λ (2 * n + 2)).mapIso (An.rProj K Λ p l hl m hΛ (n + 1)) ≪≫ An.rTrK n

/-- **`R^(2n+2) (A^(n+1)_K ⟶ Spec K)_! Λ(n+1) ≅ Λ`** (through `twTrivL`). -/
def An.rTrTwK (n : ℕ) :
    ((An.cpt K (n + 1)).Rshriek Λ (2 * n + 2)).obj (tw K Λ (l ^ m) (An K (n + 1)) (n + 1)) ≅
      unitSh Λ (Spec (CommRingCat.of K)) :=
  ((An.cpt K (n + 1)).Rshriek Λ (2 * n + 2)).mapIso (twTrivL K Λ l hl m hΛ _ _) ≪≫ An.rTrK K Λ p l hl m hΛ n

end RamanujanPetersson.EtPBC.C3

end

end

-- ===== S4.Def_RP_EtPBC_C3_AnS =====
section

/-!
# S4-EtPBC-C3, part 12: `R^q pr_!` for `pr : A^(n+1)_S ⟶ S`

`A^(n+1)_S ⊆ (P^1)^(n+1)_S` is the base change `(An.cpt K (n+1)).baseChange gS` (`S` noetherian, locally of finite
type over `K`); proper base change `bcIsoBC` along `gS` (the tower `isTower_An`) of `S4-EtPBC-C3` part 11. For
`A^(n+m)_S ⟶ A^m_S` take `S := A^m_S`.

* **`An.rTr K Λ p l hl m hΛ gS n`**: `R^(2n+2) pr_! Λ(n+1) ≅ Λ_S`;
* **`An.isZero_rshriek_over`**, **`An.isZero_rshriek_over_tw`**: `R^q pr_! Λ = R^q pr_! Λ(k) = 0` for
  `q ≠ 2n + 2`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPBC.C3

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtPBC.EtMV

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S : Scheme.{0}} [IsNoetherian S] (gS : S ⟶ Spec (CommRingCat.of K))
  [LocallyOfFiniteType gS]

/-- **`R^(2n+2) pr_! Λ(n+1) ≅ Λ_S`** for `pr : A^(n+1)_S ⟶ S`. -/
def An.rTr (n : ℕ) : (((An.cpt K (n + 1)).baseChange gS).Rshriek Λ (2 * n + 2)).obj
    (tw K Λ (l ^ m) (pullback (An.toSpecK K (n + 1)) gS) (n + 1)) ≅ unitSh Λ S :=
  haveI : LocallyOfFiniteType (gS ≫ 𝟙 (Spec (CommRingCat.of K))) := by
    rw [Category.comp_id]
    infer_instance
  (((An.cpt K (n + 1)).baseChange gS).Rshriek Λ (2 * n + 2)).mapIso
      (twPull K Λ (l ^ m) (pullback.fst (An.toSpecK K (n + 1)) gS) (n + 1)).symm ≪≫
    (bcIsoBC K Λ p l hl m hΛ (𝟙 _) gS (An.cpt K (n + 1)) (isTower_An K n) (2 * n + 2)
      (tw K Λ (l ^ m) (An K (n + 1)) (n + 1))).symm ≪≫
    (pull gS Λ).mapIso (An.rTrTwK K Λ p l hl m hΛ n) ≪≫ (pullUnit Λ gS).symm

end RamanujanPetersson.EtPBC.C3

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

omit [IsAlgClosed K] [Finite Λ] in
include hF in
theorem mom_hM : ∀ k : ℕ, FreeClosedStalks Λ (momM K Λ F k)
  | 0 => freeClosed_of_proj hF
  | 1 => freeClosed_of_proj hF
  | _ + 2 => freeClosed_of_proj hF.dual

end Hyp

end RamanujanPetersson.MomentA

end

end


