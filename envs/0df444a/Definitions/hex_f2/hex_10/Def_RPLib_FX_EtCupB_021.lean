-- Prove2me | Definitions.hex_f2.hex_10.Def_RPLib_FX_EtCupB_021
-- name    : RPLib_FX_EtCupB_021
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-16T10:33:11.295392+00:00
-- url     : https://prove2.me/theorems/f210aa04-8489-5053-ad70-e4ab96d9f763
-- title:
--   Duality for the cup pairing on the affine line, library file 021
-- statement:
--   File 021 of the library for the duality of the cup product pairing on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCupB_Thg`: S4-EtCup-B, file 30 (steps E + F): the map `θ` for a class `v = s ≫ dl`
--   * `S4.Def_RP_EtCupB_Inj`: S4-EtCup-B, file 32 (steps E + F + G): injectivity of the cup product, general compactification
--
--   **Formalization note.** One file of a library formalizing the duality of compactly supported cohomology on the affine line for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), where $K$ is an algebraic closure of a finite field of characteristic $p$ and $\Lambda$ is a finite self-injective local ring killed by a power of a prime $\ell \ne p$. The result is that for a lisse sheaf $M$ of projective $\Lambda$-modules on $\mathbb A^1_K$ that has no invariants under the wild inertia at infinity (`EtH2W.WInf`) and whose groups $H^1_c(M)$ and $H^1_c(M^\vee)$ are finite free, the cup product pairing $H^1_c(\mathbb A^1, M) \otimes H^1_c(\mathbb A^1, M^\vee) \to \Lambda(-1)$ (`cupAbs`) is perfect (`bijective_cPair_cupAbs`). It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure and relative cup pairing libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_FourB_*`, `RPLib_FX_EtCupA_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_b0.hex_b6.Def_RPLib_FX_EtCupB_006
import Definitions.hex_8d.hex_2a.Def_RPLib_FX_EtCupB_012
import Definitions.hex_08.hex_ec.Def_RPLib_FX_EtCupB_017
import Definitions.hex_42.hex_8d.Def_RPLib_FX_EtCupB_018

/-!
# Duality for the cup pairing on the affine line, library file 021

Declarations of the formalization of the perfectness of the cup product pairing
H^1_c(A^1, M) tensor H^1_c(A^1, M^dual) -> Lambda(-1) for a lisse sheaf M on the affine line that is totally
wild at infinity (bijective_cPair_cupAbs), and of its relative form on A^1 x S (a4map, isIso_a4map): extension
by zero and retraction arguments, the diagonal restriction, Kuenneth and Leray comparisons and the trace,
re-hosted declaration by declaration from the library modules below, on top of the étale sheaf, compact
support, proper base change, Kuenneth, Frobenius structure and cup pairing libraries RPLib_FX_EtPBC*,
RPLib_FX_EtArith*, RPLib_FX_Lisse2D_*, RPLib_FX_FourB_* and RPLib_FX_EtCupA_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCupB_Thg`: S4-EtCup-B, file 30 (steps E + F): the map `θ` for a class `v = s ≫ dl`
* `S4.Def_RP_EtCupB_Inj`: S4-EtCup-B, file 32 (steps E + F + G): injectivity of the cup product, general compactification
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCupB_Thg =====
section

/-!
# S4-EtCup-B, file 30 (steps E + F): the map `θ` for a class `v = s ≫ dl`

**`exists_theta_geo`**: for `v = s ≫ dl` and `D : A ⟶ A'`, if every `σ` with `σ ≫ dl = ext(phiV v) ≫ keyIso⁻¹` lifts (`hr`, steps
A + C + D), the map `φ_tot ≫ hW^*D` extends to `pP^*(I ×_Q S) ⊗ gW^*G`.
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

theorem exists_theta_geo [IsIso c.i] (gZ : c.Z ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gZ]
    (hP : ∀ x : c.Z, IsClosed ({x} : Set c.Z) → x ∉ Set.range c.j → PBCGood Λ (prZ c c) (geomPtAt x))
    {A' : EtSh Λ (c.prod c).P} (D : ((c.prod c).ext Λ).obj (boxT Λ F G) ⟶ A')
    (R : InjectiveResolution ((c.ext Λ).obj F)) (RA : InjectiveResolution (((c.prod c).ext Λ).obj (boxT Λ F G)))
    (R' : InjectiveResolution A') (Φ' : RA.cocomplex.X 0 ⟶ R'.cocomplex.X 0) (hΦ' : RA.ι.f 0 ≫ Φ' = D ≫ R'.ι.f 0)
    (ψ' : Qc RA ⟶ Qc R') (hψ' : cokernel.π (RA.ι.f 0) ≫ ψ' = Φ' ≫ cokernel.π (R'.ι.f 0))
    [PreservesFiniteLimits (push c.fbar Λ)] [PreservesFiniteLimits (push (prodPr c c) Λ)]
    {L : EtSh Λ S} (s : L ⟶ (push c.fbar Λ).obj (Qc R))
    (hr : ∀ σ : (c.ext Λ).obj (G ⊗ (pull f Λ).obj L) ⟶ (push (prodPr c c) Λ).obj (Qc RA),
      σ ≫ dl (push (prodPr c c) Λ) RA = (c.ext Λ).map (phiV K Λ p l hl m hΛ gS c hc F G hG (s ≫ dl (push c.fbar Λ) R)) ≫
        (keyIso c c gZ hP 1 (boxT Λ F G)).inv →
      ∃ r : (c.ext Λ).obj (G ⊗ (pull f Λ).obj L) ⟶ (push (prodPr c c) Λ).obj (R'.cocomplex.X 0),
        r ≫ (push (prodPr c c) Λ).map (cokernel.π (R'.ι.f 0)) = σ ≫ (push (prodPr c c) Λ).map ψ') :
    ∃ θ : (pull (CptSq.ofBC c f).gP Λ).obj (pullback (cokernel.π (R.ι.f 0))
          ((pull c.fbar Λ).map s ≫ (pullAdj c.fbar Λ).counit.app (Qc R))) ⊗ (pull (c.baseChange f).fbar Λ).obj G ⟶
        (pull (sqK c c).gP Λ).obj A',
      ((pull (CptSq.ofBC c f).gP Λ).map (inclX (cokernel.condition (R.ι.f 0))
          ((pull c.fbar Λ).map s ≫ (pullAdj c.fbar Λ).counit.app (Qc R))) ▷ (pull (c.baseChange f).fbar Λ).obj G) ≫ θ =
        phiTot K Λ gS c F G ≫ (pull (sqK c c).gP Λ).map D := by
  have : IsProper c.fbar := hc.isProper
  have : IsProper (c.baseChange f).fbar := (C2.isTower_baseChange K c hc f).isProper
  have := etale_sqK c c
  have h1 := flatClosedStalks_of_free hG
  have h2 := flatClosedStalks_pull Λ (f ≫ gS) (c.baseChange f).fbar h1
  have := tensorRight_preservesHomology (f ≫ gS) h1
  have := tensorRight_preservesEpi (f ≫ gS) h1
  have := tensorRight_preservesHomology ((c.baseChange f).fbar ≫ f ≫ gS) h2
  have := tensorRight_preservesMono ((c.baseChange f).fbar ≫ f ≫ gS) h2
  have := tensorRight_preservesEpi ((c.baseChange f).fbar ≫ f ≫ gS) h2
  have : PreservesFiniteLimits (push (c.baseChange f).fbar Λ) := push_pfl' Λ _
  have := etale_ji c
  have i4 := mono_bcF_cc c gZ hP (boxT Λ F G)
  have e3 := exists_theta_sh (CptSq.ofBC c f).gP f c.fbar (c.baseChange f).fbar (CptSq.ofBC c f).hf (sqK c c).gP (c.j ≫ c.i)
    (prodPr c c) (sqK c c).hf (isPb_sqK c c) G (extAdj c (c.fbar ≫ gS) (c.j ≫ c.i) rfl)
    (extT (CptSq.ofBC c f) F (𝟙 ((pull (pullback.fst f f) Λ).obj F)))
    ((kappaIso (c.baseChange f) ((c.baseChange f).fbar ≫ f ≫ gS) ((pull (pullback.fst f f) Λ).obj F) G).hom ≫
      inv (phi3 c c (boxT Λ F G))) R RA R' D Φ' hΦ' ψ' hψ'
    i4 s _ (tensSwap ((pull f Λ).obj L) G).symm
    (hu_geo K Λ p l hl m hΛ gS c hc F G hG gZ hP (s ≫ dl (push c.fbar Λ) R)) hr
  exact e3

end RamanujanPetersson.EtCupB

end

end

-- ===== S4.Def_RP_EtCupB_Inj =====
section

/-!
# S4-EtCup-B, file 32 (steps E + F + G): injectivity of the cup product, general compactification

**`dl_eq_zero_geo`**: for `e : F ⊗ G ⟶ Λ` with `curry e` an isomorphism, `c.i` an isomorphism and `F_! ≅ J_*J^*F_!` (`W∞`), a class
`v = s ≫ dl` whose pushed class lifts (`hr`, steps A + C + D) is zero.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

/-! KERNEL RULE s18 (S4-EtCup-A): the universe polymorphic library uses `UnivLE.self`, not `UnivLE.zero`. -/
attribute [-instance] UnivLE.zero

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C4
  RamanujanPetersson.EtArithA RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray RamanujanPetersson.EtCupA
  RamanujanPetersson.EtLpsi

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S : Scheme.{0}} [IsNoetherian S] (gS : S ⟶ Spec (CommRingCat.of K))
  [LocallyOfFiniteType gS] {X : Scheme.{0}} {f : X ⟶ S} [IsNoetherian X] [LocallyOfFiniteType (f ≫ gS)]
  (c : Cpt f) (hc : C2.IsTower K gS c.fbar) (F G : EtSh Λ X) (hG : FreeClosedStalks Λ G)

/-- **Steps E + F + G.** -/
theorem dl_eq_zero_geo [IsIso c.i] (gZ : c.Z ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gZ]
    (hP : ∀ x : c.Z, IsClosed ({x} : Set c.Z) → x ∉ Set.range c.j → PBCGood Λ (prZ c c) (geomPtAt x))
    (e : F ⊗ G ⟶ unitSh Λ X) (he : IsIso (curry e))
    (hW : IsIso ((pullAdj (c.j ≫ c.i) Λ).unit.app ((c.ext Λ).obj F)))
    (R : InjectiveResolution ((c.ext Λ).obj F)) (RA : InjectiveResolution (((c.prod c).ext Λ).obj (boxT Λ F G)))
    (R' : InjectiveResolution ((push (dP c) Λ).obj ((c.ext Λ).obj (unitSh Λ X))))
    (Φ' : RA.cocomplex.X 0 ⟶ R'.cocomplex.X 0) (hΦ' : RA.ι.f 0 ≫ Φ' = diagD c e ≫ R'.ι.f 0)
    (ψ' : Qc RA ⟶ Qc R') (hψ' : cokernel.π (RA.ι.f 0) ≫ ψ' = Φ' ≫ cokernel.π (R'.ι.f 0))
    [PreservesFiniteLimits (push c.fbar Λ)] [PreservesFiniteLimits (push (prodPr c c) Λ)]
    {L : EtSh Λ S} (s : L ⟶ (push c.fbar Λ).obj (Qc R))
    (hr : ∀ σ : (c.ext Λ).obj (G ⊗ (pull f Λ).obj L) ⟶ (push (prodPr c c) Λ).obj (Qc RA),
      σ ≫ dl (push (prodPr c c) Λ) RA = (c.ext Λ).map (phiV K Λ p l hl m hΛ gS c hc F G hG (s ≫ dl (push c.fbar Λ) R)) ≫
        (keyIso c c gZ hP 1 (boxT Λ F G)).inv →
      ∃ r : (c.ext Λ).obj (G ⊗ (pull f Λ).obj L) ⟶ (push (prodPr c c) Λ).obj (R'.cocomplex.X 0),
        r ≫ (push (prodPr c c) Λ).map (cokernel.π (R'.ι.f 0)) = σ ≫ (push (prodPr c c) Λ).map ψ') :
    s ≫ dl (push c.fbar Λ) R = 0 := by
  obtain ⟨θ, hθ⟩ := exists_theta_geo K Λ p l hl m hΛ gS c hc F G hG gZ hP (diagD c e) R RA R' Φ' hΦ' ψ' hψ' s hr
  obtain ⟨μ, hμ⟩ := exists_mu_geo K Λ gS c F G e _ θ hθ
  have h0 : IsIso (curry ((rE c.j c.i (c.j ≫ c.i) rfl F ▷ G) ≫ e)) := by
    rw [← curry_natural]
    have := isIso_rE (Λ := Λ) c.j c.i (c.j ≫ c.i) rfl F
    infer_instance
  have h1 : IsIso (curry (((pull (c.j ≫ c.i) Λ).map (inclX (cokernel.condition (R.ι.f 0))
      ((pull c.fbar Λ).map s ≫ (pullAdj c.fbar Λ).counit.app (Qc R))) ▷ G) ≫ μ)) :=
    (congrArg (fun t => IsIso (curry t)) hμ).mpr h0
  obtain ⟨t, ht⟩ := exists_lift_of_pairing (c.j ≫ c.i) (cokernel.condition (R.ι.f 0)) _
    (ShortComplex.exact_cokernel (R.ι.f 0)) G μ h1 hW
  exact dl_eq_zero_of_lift (push c.fbar Λ) (pullAdj c.fbar Λ) R s t ht

end RamanujanPetersson.EtCupB

end

end


