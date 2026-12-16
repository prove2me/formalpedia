-- Prove2me | Definitions.hex_08.hex_ec.Def_RPLib_FX_EtCupB_017
-- name    : RPLib_FX_EtCupB_017
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-16T09:39:57.309536+00:00
-- url     : https://prove2.me/theorems/08ecbcb0-6cfa-56bf-a401-68414217a09f
-- title:
--   Duality for the cup pairing on the affine line, library file 017
-- statement:
--   File 017 of the library for the duality of the cup product pairing on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtH2C_InfC2`: S4-EtH2-C phase T (InfC2): the tame step at `∞`
--   * `S4.Def_RP_EtH2C_Fin3`: S4-EtH2-C (F7, transfer): `H1K` of `A¹` at `∞` is finite
--   * `S4.Def_RP_EtH2C_H2KA1`: S4-EtH2-C (K3): the `K`-model cone `H²` at `∞` of `A¹` is bounded by the coinvariants
--   * `S4.Def_RP_EtCupB_Phi`: S4-EtCup-B, file 11 (step A): a class with zero cup products, as a map into the Leray row
--   * `S4.Def_RP_EtCupB_Kmo`: S4-EtCup-B, file 28 (step E, geometric 3): the base change `bcF 1 1` along the key square is an isomorphism
--   * `S4.Def_RP_EtCupB_Thu`: S4-EtCup-B, file 30a (steps E + F): the inputs of the map `θ` for a class `v = s ≫ dl`
--
--   **Formalization note.** One file of a library formalizing the duality of compactly supported cohomology on the affine line for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), where $K$ is an algebraic closure of a finite field of characteristic $p$ and $\Lambda$ is a finite self-injective local ring killed by a power of a prime $\ell \ne p$. The result is that for a lisse sheaf $M$ of projective $\Lambda$-modules on $\mathbb A^1_K$ that has no invariants under the wild inertia at infinity (`EtH2W.WInf`) and whose groups $H^1_c(M)$ and $H^1_c(M^\vee)$ are finite free, the cup product pairing $H^1_c(\mathbb A^1, M) \otimes H^1_c(\mathbb A^1, M^\vee) \to \Lambda(-1)$ (`cupAbs`) is perfect (`bijective_cPair_cupAbs`). It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure and relative cup pairing libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_FourB_*`, `RPLib_FX_EtCupA_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_96.hex_e5.Def_RPLib_FX_EtCupB_001
import Definitions.hex_40.hex_43.Def_RPLib_FX_EtCupB_004
import Definitions.hex_63.hex_69.Def_RPLib_FX_EtCupB_008
import Definitions.hex_dc.hex_0f.Def_RPLib_FX_EtCupB_011
import Definitions.hex_1c.hex_01.Def_RPLib_FX_EtCupB_013
import Definitions.hex_26.hex_43.Def_RPLib_FX_EtCupB_014

/-!
# Duality for the cup pairing on the affine line, library file 017

Declarations of the formalization of the perfectness of the cup product pairing
H^1_c(A^1, M) tensor H^1_c(A^1, M^dual) -> Lambda(-1) for a lisse sheaf M on the affine line that is totally
wild at infinity (bijective_cPair_cupAbs), and of its relative form on A^1 x S (a4map, isIso_a4map): extension
by zero and retraction arguments, the diagonal restriction, Kuenneth and Leray comparisons and the trace,
re-hosted declaration by declaration from the library modules below, on top of the étale sheaf, compact
support, proper base change, Kuenneth, Frobenius structure and cup pairing libraries RPLib_FX_EtPBC*,
RPLib_FX_EtArith*, RPLib_FX_Lisse2D_*, RPLib_FX_FourB_* and RPLib_FX_EtCupA_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtH2C_InfC2`: S4-EtH2-C phase T (InfC2): the tame step at `∞`
* `S4.Def_RP_EtH2C_Fin3`: S4-EtH2-C (F7, transfer): `H1K` of `A¹` at `∞` is finite
* `S4.Def_RP_EtH2C_H2KA1`: S4-EtH2-C (K3): the `K`-model cone `H²` at `∞` of `A¹` is bounded by the coinvariants
* `S4.Def_RP_EtCupB_Phi`: S4-EtCup-B, file 11 (step A): a class with zero cup products, as a map into the Leray row
* `S4.Def_RP_EtCupB_Kmo`: S4-EtCup-B, file 28 (step E, geometric 3): the base change `bcF 1 1` along the key square is an isomorphism
* `S4.Def_RP_EtCupB_Thu`: S4-EtCup-B, file 30a (steps E + F): the inputs of the map `θ` for a class `v = s ≫ dl`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtH2C_InfC2 =====
section

/-!
# S4-EtH2-C phase T (InfC2): the tame step at `∞`

* `map_II_psiInf`: `ψ∞(II) = I∞` (`map_II_eq_inertP1`); `psiII : II →* I∞`, surjective and continuous;
* **`hT_inf`**: for `n ∈ II` with `ψ∞ n = 1` and every open `V ≤ Gal(η̄)`, some power `n ^ u` (`u` prime to `l`) is
  `v · π` with `v ∈ V`, `π ∈ Pw` (finite level `L`, `a = v_l |D_L|`, tame character `θ` of order `l ^ a` on `I∞`
  pulled back to `II`, `tame_pow_mem` at the level `L ⊔ L''` of `θ ∘ ψ`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Inert
  RamanujanPetersson.EtH2W Polynomial

section Psi

variable (k : Type) [Field k] [IsAlgClosed k] (FK : Type) [Field FK] [Algebra k[X] FK] [IsFractionRing k[X] FK]

theorem psiII_surjective : Function.Surjective (psiII k FK) := by
  rintro ⟨τ, hτ⟩
  rw [← map_II_psiInf k FK] at hτ
  obtain ⟨σ, hσ, rfl⟩ := hτ
  exact ⟨⟨σ, hσ⟩, rfl⟩

end Psi

section Tame

end Tame

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_Fin3 =====
section

/-!
# S4-EtH2-C (F7, transfer): `H1K` of `A¹` at `∞` is finite

* `h1KFun : H1K → Π_s H¹(Γ ⊓ I s)` is injective (`h1KFun_injective`), so `H1K` is finite when `S` and the local
  `H¹` are (`finite_H1K_of`);
* `h1Pull`: along a continuous surjective compatible `f : A₁ →* A₂`, `H¹(A₂) ↪ H¹(A₁)` (`finite_H1_of_pull`);
* **`finite_H1K_A1`**: for `ρ` of `π₁(A¹)` with open kernel on a finite `M` (`Λ` killed by `l ^ m`, `l ≠ p`),
  `H1K ρ ⊤ (I∞)` is finite (pull back to `II` along `ψ∞`, `finite_H1II`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Inert
  RamanujanPetersson.EtH2W RamanujanPetersson.CurveCoh RamanujanPetersson.PerfectCx Polynomial

section Gen

end Gen

section Pull

end Pull

section A1

variable (k : Type) [Field k] [IsAlgClosed k] (FK : Type) [Field FK] [Algebra k[X] FK] [IsFractionRing k[X] FK]
  {Λ M : Type} [CommRing Λ] [AddCommGroup M] [Module Λ M]

theorem psiIIb_surjective (b : {b : P1 k // b ∉ Set.range (chartA1 k)}) :
    Function.Surjective (psiIIb k FK b) := by
  rintro ⟨τ, -, hτ⟩
  rw [bdA1_eq_inf k b] at hτ
  obtain ⟨σ, hσ⟩ := psiII_surjective k FK ⟨τ, hτ⟩
  refine ⟨σ, Subtype.ext ?_⟩
  have h := congrArg Subtype.val hσ
  exact h

end A1

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_H2KA1 =====
section

/-!
# S4-EtH2-C (K3): the `K`-model cone `H²` at `∞` of `A¹` is bounded by the coinvariants

For `ρ` a representation of `π₁(R_fin, 𝔽_q(T))` on a finite `Λ`-module (`l ^ n = 0` in `Λ`, `l ∤ q`), with open
kernel: **`card_h2K_A1_le`**: `#H2K(ρ ∘ φ, ⊤, I∞) ≤ #H2c(ρ ∘ φ, ⊤)` (`= #M_(π₁geo)`), i.e. the cokernel of
`H¹(π₁(A¹_K), M) → H¹(I∞, M)` is at most the coinvariants. Chain: `h2KTr` along `eTop` (`hI_A1`), `h2KCnj`
by `gamInf` (`hJ_A1`), `h2KRe` along `bdA1`, `PerfectCx.h2Equiv_lisse` (`picDivU`, `picDivX`), `h2cA1`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Inert
  RamanujanPetersson.EtCompact.RelDat RamanujanPetersson.EtPi1Geo RamanujanPetersson.Lefschetz
  RamanujanPetersson.CP4a RamanujanPetersson.PerfectCx Polynomial CurveCoh Places

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
  [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK]

/-- **The `K`-model cone `H²` at `∞` is at most the coinvariants.** -/
theorem card_h2K_A1_le {Λ : Type} [CommRing Λ] [Finite Λ] {M : Type} [AddCommGroup M] [Module Λ M] [Finite M]
    (ρ : Representation Λ (Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq)) M)
    (hρ : IsOpen (ρ.ker : Set (Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq))))
    (hρ' : IsOpen ((ρ.comp (phiG p Fq k FK)).ker : Set (Pi1 k[X] FK)))
    (l : ℕ) [Fact l.Prime] (hlq : ¬ l ∣ Fintype.card Fq) (n : ℕ) (hΛ : ((l ^ n : ℕ) : Λ) = 0) :
    Nat.card (H2K (ρ.comp (phiG p Fq k FK)) (⊤ : Subgroup (Pi1 k[X] FK))
      (fun b : Bd (chartA1 k) => inertP1 FK (chartA1 k) b.1) hρ') ≤
      Nat.card (H2c (ρ.comp (phiG p Fq k FK)) (⊤ : Subgroup (Pi1 k[X] FK))) := by
  classical
  have : CharP (RatFunc Fq) p := charP_RF Fq p
  obtain ⟨e', -, hq⟩ := FiniteField.card Fq p
  have he : 0 < (e' : ℕ) := e'.pos
  have hl0 : (l : RatFunc Fq) ≠ 0 := by
    have h1 := cast_ne_zero_of_not_dvd (F := RatFunc Fq) hq he hlq 1
    rwa [pow_one] at h1
  have : Finite (BdryS (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq) (Rinf Fq (RatFunc Fq))) :=
    finite_bdryS hq he
  letI : Fintype (BdryS (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq) (Rinf Fq (RatFunc Fq))) :=
    Fintype.ofFinite _
  have : Nonempty (BdryS (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq) (Rinf Fq (RatFunc Fq))) :=
    nonempty_bdry (bdryInf Fq (RatFunc Fq)) (fun _ => Iff.rfl)
  obtain ⟨E4, -⟩ := h2Equiv_lisse hq he hl0 n (picDivU Fq (RatFunc Fq) l hlq) (picDivX Fq (RatFunc Fq) l hlq n)
    (bdryInf Fq (RatFunc Fq)) (fun _ => Iff.rfl) hΛ ρ hρ
  have : Finite (H2c (ρ.comp (phiG p Fq k FK)) (⊤ : Subgroup (Pi1 k[X] FK))) :=
    Finite.of_surjective _ (Representation.Coinvariants.mk_surjective _)
  let E1 := h2KTr ρ (phiG p Fq k FK) (eTop p Fq k FK) (he_A1 p Fq k FK)
    (fun _ : Bd (chartA1 k) => inertiaP (primeA1 p Fq k FK)) (fun b : Bd (chartA1 k) => inertP1 FK (chartA1 k) b.1)
    (hI_A1 p Fq k FK) hρ hρ'
  let C2 := h2KCnj ρ (pi1geo (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq))
    (fun b => gamInf p Fq k FK (bdA1 p Fq k FK b)) (fun _ : Bd (chartA1 k) => inertiaP (primeA1 p Fq k FK))
    (fun b => (bdryInf Fq (RatFunc Fq)).inertia (bdA1 p Fq k FK b)) (fun b g => hJ_A1 p Fq k FK (bdA1 p Fq k FK b) g)
    hρ
  have hC2 : Function.Injective C2 := h2KCnj_injective _ _ _ _ _ _ hρ
  let E3 := h2KRe ρ (pi1geo (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq)) (bdA1 p Fq k FK)
    (bdryInf Fq (RatFunc Fq)).inertia hρ
  let E5 := (h2cA1 p Fq k FK ρ).symm
  exact Nat.card_le_card_of_injective (fun x => E5 (E4 (E3 (C2 (E1 x)))))
    (E5.injective.comp (E4.injective.comp (E3.injective.comp (hC2.comp E1.injective))))

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtCupB_Phi =====
section

/-!
# S4-EtCup-B, file 11 (step A): a class with zero cup products, as a map into the Leray row

For `v : L ⟶ R¹f_!F` (`L` on the base with free closed stalks):
* `phiV v : G ⊗ f^*L ⟶ R¹pr2_!(F ⊠ G)`, `:= (G ◁ f^*v) ≫ swap ≫ kunRelIso⁻¹`;
* `diagD e : (c.prod c).ext (F ⊠ G) ⟶ dP_* (c.ext Λ)`, the restriction to the diagonal followed by `e : F ⊗ G ⟶ Λ`;
* **`cupGen_zero_row`**: if `(v ▷ _) ≫ cupGen … e = 0` (`tr` mono) then
  `R¹fbar_*(c.ext (phiV v) ≫ keyIso⁻¹) ≫ relRowIso⁻¹ ≫ R²(π_* fbar_*)(diagD e) = 0`
  (the hypothesis of step C, `row_strong`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

/-! KERNEL RULE s18 (S4-EtCup-A): the universe polymorphic library uses `UnivLE.self`, not `UnivLE.zero`. -/
attribute [-instance] UnivLE.zero

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C4
  RamanujanPetersson.EtArithA RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray RamanujanPetersson.EtCupA

section Alg

end Alg

attribute [local instance 2000] etale_cj isProper_ccfbar isClosedImmersion_cci
attribute [local instance 2100] etale_ccj

section Diag

end Diag

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S : Scheme.{0}} [IsNoetherian S] (gS : S ⟶ Spec (CommRingCat.of K))
  [LocallyOfFiniteType gS] {X : Scheme.{0}} {f : X ⟶ S} [IsNoetherian X] [LocallyOfFiniteType (f ≫ gS)]
  (c : Cpt f) (hc : C2.IsTower K gS c.fbar) (F G : EtSh Λ X)
  (hF : ∀ q : ℕ, q ≠ 1 → IsZero ((c.Rshriek Λ q).obj F))
  (hM : FreeClosedStalks Λ ((c.Rshriek Λ 1).obj F)) (hG : FreeClosedStalks Λ G)

include hF hM hG in
/-- **A class with zero cup products dies in the diagonal.** -/
theorem cupGen_zero {T : EtSh Λ S} (tr : (c.Rshriek Λ 2).obj (unitSh Λ X) ⟶ T) [Mono tr]
    (e : F ⊗ G ⟶ unitSh Λ X) {L : EtSh Λ S} (hL : FreeClosedStalks Λ L) (v : L ⟶ (c.Rshriek Λ 1).obj F)
    (h : (v ▷ (c.Rshriek Λ 1).obj G) ≫ cupGen K Λ p l hl m hΛ gS c hc tr F G hF hM hG e = 0) :
    (c.Rshriek Λ 1).map (phiV K Λ p l hl m hΛ gS c hc F G hG v) ≫
      (lerK K Λ p l hl m hΛ gS c hc F G hF hG).inv ≫
        ((push (c.prod c).fbar Λ).rightDerived 2).map (diagD c e) = 0 := by
  have : IsProper c.fbar := hc.isProper
  have := tensorRight_preservesHomology gS (flatClosedStalks_of_free hM)
  have := tensorRight_preservesHomology (c.fbar ≫ gS)
    (flatClosedStalks_pull Λ gS c.fbar (flatClosedStalks_of_free hM))
  have := tensorRight_preservesMono (c.fbar ≫ gS)
    (flatClosedStalks_pull Λ gS c.fbar (flatClosedStalks_of_free hM))
  have := tensorRight_preservesHomology gS (flatClosedStalks_of_free hL)
  have := tensorRight_preservesHomology (c.fbar ≫ gS)
    (flatClosedStalks_pull Λ gS c.fbar (flatClosedStalks_of_free hL))
  have := tensorRight_preservesMono (c.fbar ≫ gS)
    (flatClosedStalks_pull Λ gS c.fbar (flatClosedStalks_of_free hL))
  have h0 : (v ▷ (c.Rshriek Λ 1).obj G) ≫ (kunnethIso Λ K p l hl m hΛ gS c hc c hc F G 1 hF hM hG 1).inv ≫
      ((push (c.prod c).fbar Λ).rightDerived 2).map (diagD c e) = 0 := by
    have h1 : ((v ▷ (c.Rshriek Λ 1).obj G) ≫ (kunnethIso Λ K p l hl m hΛ gS c hc c hc F G 1 hF hM hG 1).inv ≫
        diagRes Λ c 2 (boxT Λ F G) ≫ (c.Rshriek Λ 2).map (diagTens Λ F G ≫ e)) ≫ tr = 0 := by
      rw [Category.assoc, Category.assoc, Category.assoc]
      exact h
    have h2 := (cancel_mono tr).1 (h1.trans zero_comp.symm)
    rw [diagRes_diagD, ← Category.assoc, ← Category.assoc] at h2
    rw [← Category.assoc]
    exact (cancel_mono (ambCore Λ (dP c) (c.prod c).fbar c.fbar (dP_fbar c) 2
      ((c.ext Λ).obj (unitSh Λ X))).hom).1 (h2.trans zero_comp.symm)
  have hz := projMor_natural_L c (c.fbar ≫ gS) G v 1
  have key := phi_alg (v ▷ (c.Rshriek Λ 1).obj G) (kunnethIso Λ K p l hl m hΛ gS c hc c hc F G 1 hF hM hG 1)
    (tensSwap ((c.Rshriek Λ 1).obj G) ((c.Rshriek Λ 1).obj F)) (tensSwap ((c.Rshriek Λ 1).obj G) L)
    ((c.Rshriek Λ 1).obj G ◁ v) (swap_whisker Λ ((c.Rshriek Λ 1).obj G) v).symm
    (projIso K Λ p l hl m hΛ gS c hc ((c.Rshriek Λ 1).obj F) hM 1 G) (projIso K Λ p l hl m hΛ gS c hc L hL 1 G)
    ((c.Rshriek Λ 1).map (G ◁ (pull f Λ).map v)) hz
    ((c.Rshriek Λ 1).mapIso (kunRelIso Λ K p l hl m hΛ gS c hc F G hG 1 ≪≫
      tensSwap ((pull f Λ).obj ((c.Rshriek Λ 1).obj F)) G)) (lerK K Λ p l hl m hΛ gS c hc F G hF hG) (by
        have e1 : kunnethIso Λ K p l hl m hΛ gS c hc c hc F G 1 hF hM hG 1 =
          Iso.refl _ ≪≫ kunIso Λ K p l hl m hΛ gS c hc c hc F G 1 hF hM hG 1 ≪≫ tensSwap _ _ := rfl
        rw [e1, Iso.refl_trans, kunIso, lerK, Iso.trans_assoc, Iso.trans_assoc]) _ h0
  rw [phiV, Functor.map_comp, Category.assoc]
  exact key

end RamanujanPetersson.EtCupB

end

end

-- ===== S4.Def_RP_EtCupB_Kmo =====
section

/-!
# S4-EtCup-B, file 28 (step E, geometric 3): the base change `bcF 1 1` along the key square is an isomorphism

* `isIso_bcF_key`, **`unit_key_inv`**: `unit ≫ J^*(ext a ≫ keyIso⁻¹) ≫ bcF 1 1 = a ≫ R¹(φ₃⁻¹)`;
* `isIso_bcCell_key`: the cell of the key square is an isomorphism at every object;
* `ptNT`: `pullTensMap` as a natural transformation; `tensorRight_preservesEpi`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C4
  RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray RamanujanPetersson.EtArithA RamanujanPetersson.EtCupA

section Alg

end Alg

variable {Λ : Type} [CommRing Λ]

section Chi

variable {S X0 Y : Scheme.{0}} {f0 : X0 ⟶ S} {g : Y ⟶ S} (c0 : Cpt f0) (d : Cpt g)

variable [IsIso d.i] {K : Type} [Field K] (gZ : d.Z ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gZ]
  (hP : ∀ x : d.Z, IsClosed ({x} : Set d.Z) → x ∉ Set.range d.j → PBCGood Λ (prZ c0 d) (geomPtAt x)) (q : ℕ)
  (E : EtSh Λ (pullback f0 g))

include gZ hP in
/-- **The base change along the key square is an isomorphism.** -/
theorem isIso_bcF_key :
    IsIso (bcKey c0 d q (𝟙 ((pull (sqK c0 d).gP Λ).obj (((c0.prod d).ext Λ).obj E)))) := by
  have := isIso_rE (Λ := Λ) d.j d.i (d.j ≫ d.i) rfl (((c0.baseChange g).Rshriek Λ q).obj E)
  exact isoLeft_alg _ _ _ _ ((key_rE c0 d gZ hP q E).trans (bcKey_phi3 c0 d q E))

end Chi

end RamanujanPetersson.EtCupB

end

end

-- ===== S4.Def_RP_EtCupB_Thu =====
section

/-!
# S4-EtCup-B, file 30a (steps E + F): the inputs of the map `θ` for a class `v = s ≫ dl`

`phiTot`, `hu_geo`, `mono_bcF_cc`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

/-! KERNEL RULE s18 (S4-EtCup-A): the universe polymorphic library uses `UnivLE.self`, not `UnivLE.zero`. -/
attribute [-instance] UnivLE.zero

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C4
  RamanujanPetersson.EtArithA RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray RamanujanPetersson.EtCupA

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S : Scheme.{0}} [IsNoetherian S] (gS : S ⟶ Spec (CommRingCat.of K))
  [LocallyOfFiniteType gS] {X : Scheme.{0}} {f : X ⟶ S} [IsNoetherian X] [LocallyOfFiniteType (f ≫ gS)]
  (c : Cpt f) (hc : C2.IsTower K gS c.fbar) (F G : EtSh Λ X) (hG : FreeClosedStalks Λ G)

section Diag

variable {S' X' : Scheme.{0}} {f' : X' ⟶ S'} (c' : Cpt f') {Λ' : Type} [CommRing Λ']

/-- `isIso_bcF_key` in the diagonal case, spelled with `prodPr`. -/
theorem mono_bcF_cc [IsIso c'.i] {K' : Type} [Field K'] (gZ : c'.Z ⟶ Spec (CommRingCat.of K')) [LocallyOfFiniteType gZ]
    (hP : ∀ x : c'.Z, IsClosed ({x} : Set c'.Z) → x ∉ Set.range c'.j → PBCGood Λ' (prZ c' c') (geomPtAt x))
    (E : EtSh Λ' (pullback f' f')) :
    Mono (bcF (push (prodPr c' c') Λ') (push (c'.baseChange f').fbar Λ') (pull (sqK c' c').gP Λ') (pull (c'.j ≫ c'.i) Λ')
      (bcCell Λ' (sqK c' c').gP (c'.j ≫ c'.i) (prodPr c' c') (c'.baseChange f').fbar (sqK c' c').hf) 1
      (𝟙 ((pull (sqK c' c').gP Λ').obj (((c'.prod c').ext Λ').obj E)))) :=
  @IsIso.mono_of_iso _ _ _ _ _ (isIso_bcF_key c' c' gZ hP 1 E)

end Diag

end RamanujanPetersson.EtCupB

end

end


