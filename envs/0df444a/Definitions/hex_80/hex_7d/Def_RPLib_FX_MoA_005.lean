-- Prove2me | Definitions.hex_80.hex_7d.Def_RPLib_FX_MoA_005
-- name    : RPLib_FX_MoA_005
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T04:26:05.000343+00:00
-- url     : https://prove2.me/theorems/807d00b0-56b5-5448-9433-1247dfebeeec
-- title:
--   Katz's fourth-moment reduction, library file 005
-- statement:
--   File 005 of the library for Katz's fourth-moment reduction: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCupB_Cns`: S4-EtCup-B, file 50: the duality of the consumers' families (S4-MomentA)
--   * `S4.Def_RP_MomentA_Gbv`: S4-MomentA, file 25: the rows `G` and `Ḡ` on `A²` live in degree 1 only
--   * `S4.Def_RP_EtLin_LerT`: S4-EtLin, LerT: the one-row Leray isomorphism of sheaves, `Λ`-linearly
--   * `S4.Def_RP_FourierA_P8Ab1`: S4-FourierA, part 7a: **P8 absolute on `A^1`** and the one-row Leray tools for `A^2`
--   * `S4.Def_RP_MomentA_Rws`: S4-MomentA, file 26: the rows `G`, `Ḡ` pulled back to the tower model of `A²`
--   * `S4.Def_RP_MomentA_Mdt`: S4-MomentA, file 27: the data of the fourth moment
--
--   **Formalization note.** One file of a library formalizing Katz's reduction of the fourth moment of his auxiliary sheaf (`momentIso`): for a lisse sheaf $\mathcal F$ on $\mathbb A^1$ over $\overline{\mathbb F}_q$ and $\mathcal G = R^1 \mathrm{pr}_!(\mathrm{pr}_T^*\mathcal F \otimes \mathcal L_\psi(T^N + aT + bT^e))$ on $\mathbb A^2$ (and $\overline{\mathcal G}$ the same with $\mathcal F^\vee$ and $-\psi$), $H^n_c(\mathbb A^2, \mathcal G \otimes \mathcal G \otimes \overline{\mathcal G} \otimes \overline{\mathcal G})$ is isomorphic to $H^n_c(\mathbb A^4, i_* i^* W)$ for the subvariety $V : T_0 + T_1 = T_2 + T_3, T_0^e + T_1^e = T_2^e + T_3^e$ of $\mathbb A^4$, by four Leray steps along $\mathbb A^6 \to \mathbb A^2$, a second Leray step along $\mathbb A^6 \to \mathbb A^4$ and Fourier orthogonality. It builds on the published libraries `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1_*`, `RPLib_FX_FourC_*`, `RPLib_FX_RkF_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132 (the fourth moment, pp. 29-32); P. Deligne, Cohomologie etale (SGA 4 1/2), Sommes trig.; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_02.hex_60.Def_RPLib_FX_EtCupA_001
import Definitions.hex_f1.hex_dd.Def_RPLib_FX_EtCupA_006

/-!
# Katz's fourth-moment reduction, library file 005

Declarations of the formalization of Katz's reduction of the fourth moment of the auxiliary sheaf G on the
affine plane (momentIso): H^n_c(A^2, G (x) G (x) Gbar (x) Gbar) is isomorphic to H^n_c(A^4, i_* i^* W) for the
subvariety V of A^4, by four Leray steps along A^6 -> A^2, a second Leray step along A^6 -> A^4 and Fourier
orthogonality, re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_FourC_*, RPLib_FX_RkF_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCupB_Cns`: S4-EtCup-B, file 50: the duality of the consumers' families (S4-MomentA)
* `S4.Def_RP_MomentA_Gbv`: S4-MomentA, file 25: the rows `G` and `Ḡ` on `A²` live in degree 1 only
* `S4.Def_RP_EtLin_LerT`: S4-EtLin, LerT: the one-row Leray isomorphism of sheaves, `Λ`-linearly
* `S4.Def_RP_FourierA_P8Ab1`: S4-FourierA, part 7a: **P8 absolute on `A^1`** and the one-row Leray tools for `A^2`
* `S4.Def_RP_MomentA_Rws`: S4-MomentA, file 26: the rows `G`, `Ḡ` pulled back to the tower model of `A²`
* `S4.Def_RP_MomentA_Mdt`: S4-MomentA, file 27: the data of the fourth moment
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCupB_Cns =====
section

/-!
# S4-EtCup-B, file 50: the duality of the consumers' families (S4-MomentA)

* **`famDual`**: `R¹ pr_!(L_ψ(-f) ⊗ pr^*M^∨) ≅ Hom(R¹ pr_!(L_ψ(f) ⊗ pr^*M), Λ(-1))` on `S`, for `W∞` fibres;
* **`auxDual`**: the case of Katz's auxiliary sheaves `G = R¹ pr_!(pr^*F ⊗ L_ψ(T^N + aT + bT^e))` on `A²`;
* `auxDualU`: `Ḡ ≅ G^∨` (the geometric form, `Λ(-1)` trivialised).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

/-! KERNEL RULE s18 (S4-EtCup-A): the universe polymorphic library uses `UnivLE.self`, not `UnivLE.zero`. -/
attribute [-instance] UnivLE.zero

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C3
  RamanujanPetersson.EtPBC.C4 RamanujanPetersson.EtCompact RamanujanPetersson.EtCupA RamanujanPetersson.EtLpsi
  RamanujanPetersson.EtOrth RamanujanPetersson.AuxSheaf RamanujanPetersson.Lisse2D
  RamanujanPetersson.EtFinite Polynomial

variable (p : ℕ) [Fact p.Prime] (Fq K : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)] [Field K]
  [IsAlgClosed K] [Algebra Fq K] [Algebra.IsAlgebraic Fq K] [ExpChar K p] [PerfectRing K p]
  (Λ : Type) [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [Finite Λ] [Module.Injective Λ Λ] (ψ : AddChar Fq Λ)
  (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (hlp : l ≠ p) (m : ℕ) (hm : 0 < m)

/-- The conjugate auxiliary sheaf `R¹ pr_!(pr^*F^∨ ⊗ L_ψ(-(T^N + aT + bT^e)))` on `A²`. -/
def auxRbar (F : EtSh Λ (A1 K)) (N e : ℕ) : EtSh Λ (AnP K 2) :=
  (((A1.cpt K).baseChange (AnP.toSpecK K 2)).Rshriek Λ 1).obj
    (famSh Fq K Λ ψ (AnP.toSpecK K 2) (-(g2Fn K N e)) (dualSh F))

end RamanujanPetersson.EtCupB

end

end

-- ===== S4.Def_RP_MomentA_Gbv =====
section

/-!
# S4-MomentA, file 25: the rows `G` and `Ḡ` on `A²` live in degree 1 only

* **`auxR_van`**: `R^q pr_!(pr^*F ⊗ L_ψ(T^N + z₀T + z₁T^e)) = 0` for `q ≠ 1`;
* **`auxRbar_van`**: the same for `pr^*F^∨ ⊗ L_ψ(-(T^N + z₀T + z₁T^e))` (W∞ passes through the
  perfect pairing `famPair (evU F)`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial

noncomputable section

namespace RamanujanPetersson.MomentA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLpsi
  RamanujanPetersson.EtOrth RamanujanPetersson.AuxSheaf RamanujanPetersson.EtCupB
  RamanujanPetersson.EtCupA RamanujanPetersson.EtFinite RamanujanPetersson.Lisse2D

section Van

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (ψ : AddChar Fq Λ) (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0)
  (m : ℕ) (hΛ' : ((l ^ m : ℕ) : Λ) = 0)
  (F : EtSh Λ (A1 K)) (hF : IsLisseProj Λ F) (N e : ℕ) (hN : 1 < N) (he : e < N)
  (hpN : ¬ ringChar Fq ∣ N) (hψ : ∃ a, IsUnit (ψ a - 1)) (hFb : EtH2W.UpperTriv K F (N : ℚ))

omit [IsLocalRing Λ] in
include p hl hΛ' hF hN he hpN hψ hFb in
theorem auxR_van (q : ℕ) (hq : q ≠ 1) : IsZero (auxR Fq K Λ ψ F N e q) := by
  rcases q with _ | _ | _ | q
  · exact auxR_zero Fq K Λ ψ p l hl m hΛ' F hF.isLisse N e
  · exact absurd rfl hq
  · exact auxR_two Fq K Λ ψ p l hl m hΛ' F hF.isLisse N e hN he hpN hψ hFb
  · exact auxR_add_three Fq K Λ ψ p l hl m hΛ' F N e (q + 3) (by omega)

end Van

end RamanujanPetersson.MomentA

end

end

-- ===== S4.Def_RP_EtLin_LerT =====
section

/-!
# S4-EtLin, LerT: the one-row Leray isomorphism of sheaves, `Λ`-linearly

`lerayPushEquivL` (`H^m(Y, R^i h_* N) ≃ₗ[Λ] H^(m+i)(X, N)`), `hcUnivExtEquivL`; underlying maps S4-EtLeray's
`lerayPushEquiv`, `hcUnivExtEquiv` (`rfl`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtLin

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC RamanujanPetersson.EtLeray

universe u

section Sh

variable (Λ : Type u) [CommRing Λ]

/-- `hcUnivExtEquiv`, `Λ`-linearly. -/
def hcUnivExtEquivL {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f) (F : EtSh Λ X) (n : ℕ) :
    c.Hc Λ Set.univ F n ≃ₗ[Λ] H Λ ((c.ext Λ).obj F) n :=
  HisoL Λ ((c.ext Λ).mapIso (cutUnivIso F)) n

end Sh

end RamanujanPetersson.EtLin

end

end

-- ===== S4.Def_RP_FourierA_P8Ab1 =====
section

/-!
# S4-FourierA, part 7a: **P8 absolute on `A^1`** and the one-row Leray tools for `A^2`

`A^1 = An K 1`, `A^2 = An K 2 = A^1 ×_K A^1` (S4-EtCompact `An`), coordinates `T1` (base) and `T2` (fibre of
`An.proj K 1`), constants `c_j ∈ Γ(Spec K, ⊤)`.
* `h_eq_zero_of_isZero`, `subsingleton_hc_of_isZero`: cohomology of a zero sheaf vanishes;
* `isZero_rshriek_lpsiLin_unit`: `R^q pr_! L_psi(g + t·h) = 0` for every `q` when `h` is a unit;
* `hc_an_lt`: low degrees of the one-row Leray for `A^(n+1) ⟶ A^n`;
* `kerA1 c = L_psi(c·T)` on `A^1`, **`subsingleton_hc_an1`**: `H^k_c(A^1, L_psi(c·T)) = 0` for `c ≠ 0`;
* `kerA2 c1 c2 = L_psi(c1·T1 + c2·T2)` on `A^2` (used in part 7b).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.FourierA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth RamanujanPetersson.EtLeray RamanujanPetersson.EtPBC.C3

section Zero

variable {Λ : Type} [CommRing Λ]

theorem h_eq_zero_of_isZero {X : Scheme.{0}} {G : EtSh Λ X} (hG : IsZero G) {n : ℕ} (e : H Λ G n) : e = 0 := by
  rw [← Abelian.Ext.comp_mk₀_id e, hG.eq_of_src (𝟙 G) 0, Abelian.Ext.mk₀_zero, Abelian.Ext.comp_zero]

theorem subsingleton_hc_of_isZero {X B : Scheme.{0}} {f : X ⟶ B} (c : Cpt f) {F : EtSh Λ X} (hF : IsZero F)
    (n : ℕ) : Subsingleton (c.Hc Λ Set.univ F n) := by
  have hZ : IsZero ((c.ext Λ).obj (cut Λ Set.univ F)) := Functor.map_isZero _ (hF.of_iso (cutUnivIso F))
  exact ⟨fun a b => (h_eq_zero_of_isZero hZ a).trans (h_eq_zero_of_isZero hZ b).symm⟩

end Zero

section Unit

end Unit

section An

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

/-- `L_psi(c·T)` on `A^1 = An K 1`. -/
abbrev kerA1 (c : Γ(Spec (CommRingCat.of K), ⊤)) : EtSh Λ (An K 1) :=
  Lpsi Fq Λ ψ (An K 1) (ιP Fq K (An.toSpecK K 0)) (linP K (An.toSpecK K 0) 0 c)

end An

end RamanujanPetersson.FourierA

end

end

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

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth RamanujanPetersson.AuxSheaf RamanujanPetersson.EtCupB RamanujanPetersson.EtFinite RamanujanPetersson.Lisse2D RamanujanPetersson.FourierA

section Fn

variable (K : Type) [Field K] [IsAlgClosed K] {S S₀ : Scheme.{0}} (gS₀ : S₀ ⟶ Spec (CommRingCat.of K))
  (gS : S ⟶ Spec (CommRingCat.of K)) (g : S ⟶ S₀) (hg : g ≫ gS₀ = gS)

omit [IsAlgClosed K] in
theorem neg_famFn (a b c : K[X]) (z₁ z₂ : Γ(S, ⊤)) :
    famFn K gS (-a) (-b) (-c) z₁ z₂ = -famFn K gS a b c z₁ z₂ := by
  rw [famFn, famFn, liftT, liftT, liftT, liftT, liftT, liftT, map_neg, map_neg, map_neg, map_neg,
    map_neg, map_neg]
  ring

end Fn

section Rows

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

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth RamanujanPetersson.AuxSheaf RamanujanPetersson.EtCupB RamanujanPetersson.EtCupA RamanujanPetersson.EtFinite RamanujanPetersson.Lisse2D RamanujanPetersson.FourierA RamanujanPetersson.EtPBC.C4

section Dat

end Dat

section Hyp

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (ψ : AddChar Fq Λ) (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0)
  (m : ℕ) (hΛ' : ((l ^ m : ℕ) : Λ) = 0)
  (F : EtSh Λ (A1 K)) (hF : IsLisseProj Λ F) (N e : ℕ) (hN : 1 < N) (he : e < N)
  (hpN : ¬ ringChar Fq ∣ N) (hψ : ∃ a, IsUnit (ψ a - 1)) (hFb : EtH2W.UpperTriv K F (N : ℚ))

omit [IsLocalRing Λ] in
include p hl hΛ' in
/-- Free closed stalks of `G` (from the fibrewise count `K4C`). -/
theorem freeClosed_auxR' (r : ℕ) (hK : K4C Fq K Λ ψ F N e r) :
    FreeClosedStalks Λ (auxR Fq K Λ ψ F N e 1) := fun y hy => by
  have := EtPBC.isIso_geomPtAt (AnP.toSpecK K 2) y hy
  obtain ⟨B⟩ := auxR_stalk_basis Fq K Λ ψ p l hl m hΛ' F N e r hK (geomPtAt y)
  exact ⟨Module.Free.of_basis B, Module.Finite.of_basis B⟩

end Hyp

end RamanujanPetersson.MomentA

end

end


