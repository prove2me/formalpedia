-- Prove2me | Definitions.hex_81.hex_57.Def_RPLib_FX_EC1b_035
-- name    : RPLib_FX_EC1b_035
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T15:33:22.160197+00:00
-- url     : https://prove2.me/theorems/8157c680-302e-5e82-a3b5-e962c29c6a3c
-- title:
--   Frobenius-compatible H^1_c curve bridge on A^1, library file 035
-- statement:
--   File 035 of the library for the Frobenius-compatible $H^1_c$ curve bridge on $\mathbb A^1$: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_C1b_Red5`: S4-EtArith-C1b, (O1) at `∞` reduced to the arithmetic step (S5)
--   * `S4.Def_RP_EtArith_C1b_RedB`: S4-EtArith-C1b: reduction of (O1) to twisted specialization for `j_* G`
--   * `S4.Def_RP_EtArith_C1b_S5`: S4-EtArith-C1b, (S5) proved: the twisted specialization at `∞` (O1) holds unconditionally
--
--   **Formalization note.** One file of a library formalizing the Frobenius compatibility of the $H^1_c$ curve bridge on $\mathbb A^1$ over $\overline{\mathbb F}_q$ (`frobBr_A1_uncond`): for a lisse Weil sheaf $\mathcal G$ on $\mathbb A^1$, the identification of $H^1_c(\mathbb A^1, \mathcal G)$ with the compactly supported $H^1$ of the $\pi_1$-representation (boundary inertia at $\infty$) carries the arithmetic Frobenius to the $\pi_1$-model Frobenius, once the boundary datum at $\infty$ is transported by the twisted specialization at infinity (`c1g_infTw`, Weil II 1.1.10 / SGA 4 1/2 Rapport 1.6). It builds on the published libraries `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtArith*`, `RPLib_FX_MoA_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980), 1.1.10; P. Deligne, Cohomologie etale (SGA 4 1/2), Rapport, 1.6 (Frobenius and the trace formula on a curve); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_bf.hex_cb.Def_RPLib_FX_EC1b_016
import Definitions.hex_c0.hex_b9.Def_RPLib_FX_EC1b_026
import Definitions.hex_b1.hex_fe.Def_RPLib_FX_EC1b_027
import Definitions.hex_73.hex_2a.Def_RPLib_FX_EC1b_031
import Definitions.hex_8a.hex_c8.Def_RPLib_FX_EC1b_032

/-!
# Frobenius-compatible H^1_c curve bridge on A^1, library file 035

Declarations of the formalization of the boundary sigma-transport on A^1 (Weil II 1.1.10, SGA 4 1/2 Rapport
1.6, in the pi1 model): the twisted specialization at infinity holds, so the curve bridge
H^1_c(A^1, G) = H^1_c of the pi1 representation intertwines the arithmetic Frobenius with the pi1-model Frobenius,
re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_EtArith*_*, RPLib_FX_MoA_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArith_C1b_Red5`: S4-EtArith-C1b, (O1) at `∞` reduced to the arithmetic step (S5)
* `S4.Def_RP_EtArith_C1b_RedB`: S4-EtArith-C1b: reduction of (O1) to twisted specialization for `j_* G`
* `S4.Def_RP_EtArith_C1b_S5`: S4-EtArith-C1b, (S5) proved: the twisted specialization at `∞` (O1) holds unconditionally
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_C1b_Red5 =====
section

/-!
# S4-EtArith-C1b, (O1) at `∞` reduced to the arithmetic step (S5)

`C1gS5`: the stabiliser statement (S5) for a twisted stabiliser `g` at `p1Pt ∞`.
`c1g_spTwG_of_S5`: `C1gS5 → C1gSpTwG` at `chartA1 k`, `bInf k` (S2, S3, S4 and the formal assembly are proved).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory
open scoped Pointwise

noncomputable section

namespace RamanujanPetersson.Degeneration

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth
  RamanujanPetersson.EtFinite RamanujanPetersson.Lisse2D RamanujanPetersson.EtArithA RamanujanPetersson.EtArithB2
  RamanujanPetersson.EtArithB2T RamanujanPetersson.AuxSheaf RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtArithP
  RamanujanPetersson.EtLeray RamanujanPetersson.EtArithB1 RamanujanPetersson.EtArithC1
  RamanujanPetersson.EtCompact.RelAlg RamanujanPetersson.EtCompact.RelDat Polynomial

open RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtSpecial

section Red5

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
  [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK]
  (φ : Pi1 Fq[X] (RatFunc Fq)) (τ : k ≃+* k) (τA : k[X] ≃+* k[X]) (τK : FK ≃+* FK)
  (hs : ∀ c : FK, sigTA1 p Fq k FK φ (algebraMap FK (maxUnram k[X] FK) c) =
    algebraMap FK (maxUnram k[X] FK) (τK c))
  (hτ : ∀ a : k[X], τK (algebraMap k[X] FK a) = algebraMap k[X] FK (τA a))
  (Λ : Type) [CommRing Λ] [Finite Λ]

/-- **(O1) for a generic `Spec`-typed chart, from (S5).** -/
theorem c1g_spTwG_gen (c : Spec (CommRingCat.of k[X]) ⟶ P1 k) [IsOpenImmersion c] (j : Spec (CommRingCat.of k[X]) ⟶ P1 k)
    [IsOpenImmersion j] [Nonempty (pullback c j : Scheme.{0})] (y : Spec (CommRingCat.of k[X])) (hy : IsClosed ({y} : Set (Spec (CommRingCat.of k[X]))))
    (s : P1 k) (hcs : c y = s)
    (hc : c ≫ (sigP1 τ).hom = (specAut (Polynomial.mapEquiv τ)).hom ≫ c)
    (hU : j ≫ (sigP1 τ).hom = (specAut τA).hom ≫ j)
    (σs : Spec (CommRingCat.of (geomPtAt s).Ω) ⟶ Spec (CommRingCat.of (geomPtAt s).Ω))
    (hσs : (geomPtAt s).pt ≫ (sigP1 τ).hom = σs ≫ (geomPtAt s).pt)
    (H5 : C1gS5G p Fq k FK φ τ τK hs c j y) (G : EtSh Λ (Spec (CommRingCat.of k[X]))) (hG : IsLisse Λ G) :
    ∃ (h0 : Pi1 k[X] FK)
      (σ : Spec (CommRingCat.of (geomPtAt s).Ω) ⟶ Spec (CommRingCat.of (geomPtAt s).Ω))
      (hσ : (geomPtAt s).pt ≫ (sigP1 τ).hom = σ ≫ (geomPtAt s).pt),
      (Lefschetz.pi1Congr (EtPi1Geo.hU Fq) φ * EtPi1Geo.phiG p Fq k FK h0) • EtPi1Geo.primeA1 p Fq k FK =
          EtPi1Geo.primeA1 p Fq k FK ∧
        ∀ x : stalk Λ ((push j Λ).obj G) s,
          (EtArithB1.eG k[X] FK τA (sigTA1 p Fq k FK φ) τK hs hτ Λ G).hom.hom
              ((c1gSpC k Λ k[X] c j y hy s hcs ((pull (specAut τA).hom Λ).obj G)).hom
                ((((geomPtAt s).stalkF Λ).map ((bcCell Λ (specAut τA).hom (sigP1 τ).hom j j hU).app G)).hom
                  (((ptSq (sigP1 τ).hom (geomPtAt s) (geomPtAt s) σ hσ).stalkTr ((push j Λ).obj G)).hom x))) =
            EssSurj.fibRep k[X] FK G hG h0 ((c1gSpC k Λ k[X] c j y hy s hcs G).hom x) := by
  subst hcs
  have hsq : (pullback.fst c j ≫ (specAut (Polynomial.mapEquiv τ)).hom) ≫ c =
      (pullback.snd c j ≫ (specAut τA).hom) ≫ j := by
    rw [Category.assoc, ← hc, ← Category.assoc, pullback.condition, Category.assoc, hU, Category.assoc]
  have wB : pullback.fst c j ≫ (specAut (Polynomial.mapEquiv τ)).hom =
      pullback.lift _ _ hsq ≫ pullback.fst c j := (pullback.lift_fst _ _ hsq).symm
  have hci : pullback.snd c j ≫ (specAut τA).hom = pullback.lift _ _ hsq ≫ pullback.snd c j :=
    (pullback.lift_snd _ _ hsq).symm
  obtain ⟨S, hS, ⟨ℓη, wη, H1, H0⟩, h4⟩ := c1g_s4bC k[X] k[X] (pullback.fst c j) (pullback.snd c j) Λ
    (Polynomial.mapEquiv τ) τA (pullback.lift _ _ hsq) wB hci FK (sigTA1 p Fq k FK φ) τK hs hτ
  obtain ⟨ℓ, wX, -, -⟩ := c1g_lift_of_sigO c y hc σs hσs
  obtain ⟨g, hg0⟩ := c1g_exists_twStab k[X] (Polynomial.mapEquiv τ) S hS y ℓ wX
  have hg := c1g_sp_tr_of k k[X] (Polynomial.mapEquiv τ) S hS Λ y hy ℓ wX g hg0
  obtain ⟨σ, hσ, hfin⟩ := c1g_finG k Λ k[X] c j y hy (Polynomial.mapEquiv τ) τA FK (sigTA1 p Fq k FK φ) τK hs hτ
    S hS (c y) rfl (sigP1 τ).hom (pullback.lift _ _ hsq) hU hc wB hci ℓ wX g hg h4
  refine ⟨GenBr.genToPi1 k[X] FK (EtCompact.GenTr.genGal k[X] k[X] (pullback.fst c j) (pullback.snd c j) g), σ, hσ,
    H5 S hS (pullback.lift _ _ hsq) ℓη wη H1 H0 g hg0, fun x => ?_⟩
  rw [EssSurj.fibRep_genToPi1]
  exact hfin G x

/-- **(O1) at `∞` from (S5)**: `C1gSpTwG` at `chartA1 k`, `bInf k`. -/
theorem c1g_spTwG_of_S5 (hU : chartA1 k ≫ (sigP1 τ).hom = (specAut τA).hom ≫ chartA1 k)
    (H5 : C1gS5G p Fq k FK φ τ τK hs (p1Chart k (EtArithC1.bInf k).1) (chartA1 k) (p1Pt k (EtArithC1.bInf k).1)) :
    C1gSpTwG p Fq k FK φ τ τA τK hs hτ Λ (chartA1 k) (EtArithC1.bInf k) hU := by
  have hc : p1Chart k (EtArithC1.bInf k).1 ≫ (sigP1 τ).hom =
      (specAut (Polynomial.mapEquiv τ)).hom ≫ p1Chart k (EtArithC1.bInf k).1 := by
    show p1Chart k (P1.infPt k) ≫ _ = _ ≫ p1Chart k (P1.infPt k)
    rw [EtPi1Geo.p1Chart_infPt]
    exact c1g_chartA1'_sigP1 τ
  obtain ⟨σs, hσs⟩ := c1g_exists_sig_eqInf k τ (EtArithC1.bInf k).1 rfl
  intro G hG
  obtain ⟨h0, σ, hσ, hst, hx⟩ := c1g_spTwG_gen p Fq k FK φ τ τA τK hs hτ Λ (p1Chart k (EtArithC1.bInf k).1)
    (chartA1 k) (p1Pt k (EtArithC1.bInf k).1) (isClosed_p1Pt k _ (bd_closed (chartA1 k) (EtArithC1.bInf k)))
    (EtArithC1.bInf k).1 (p1Chart_p1Pt k _) hc hU σs hσs H5 G hG
  refine ⟨h0, σ, hσ, hst, fun x => ?_⟩
  rw [c1g_spHom'_unfS, c1g_spHom'_unfS]
  exact hx x

end Red5

end RamanujanPetersson.Degeneration

end


end

-- ===== S4.Def_RP_EtArith_C1b_RedB =====
section

/-!
# S4-EtArith-C1b: reduction of (O1) to twisted specialization for `j_* G`

`c1g_red_genH`: for a chart `j : Spec k[X] ⟶ P¹` and a boundary point `b`, `C1gSpTwG j b hUj → C1gInfTwG j b hUj`
(from `c1g_unit_bc`, `stalkTr_natural`, `spHom'_natural` and the definition of `Th`).
`c1g_infTw_of_spTwG`: the case `chartA1 k`, `bInf k`: `C1gSpTwG (chartA1 k) (bInf k) hU → C1gInfTw hU`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory
open scoped Pointwise

noncomputable section

namespace RamanujanPetersson.Degeneration

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth
  RamanujanPetersson.EtFinite RamanujanPetersson.Lisse2D RamanujanPetersson.EtArithA RamanujanPetersson.EtArithB2
  RamanujanPetersson.EtArithB2T RamanujanPetersson.AuxSheaf RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtArithP
  RamanujanPetersson.EtLeray RamanujanPetersson.EtArithB1 RamanujanPetersson.EtArithC1
  RamanujanPetersson.EtCompact.RelAlg RamanujanPetersson.EtCompact.RelDat Polynomial

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
  [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK]
  (φ : Pi1 Fq[X] (RatFunc Fq)) (τ : k ≃+* k) (τA : k[X] ≃+* k[X]) (τK : FK ≃+* FK)
  (hs : ∀ c : FK, sigTA1 p Fq k FK φ (algebraMap FK (maxUnram k[X] FK) c) =
    algebraMap FK (maxUnram k[X] FK) (τK c))
  (hτ : ∀ a : k[X], τK (algebraMap k[X] FK a) = algebraMap k[X] FK (τA a))
  (Λ : Type) [CommRing Λ] [Finite Λ]

theorem c1g_infTw_of_spTwG (hU : chartA1 k ≫ (sigP1 τ).hom = (specAut τA).hom ≫ chartA1 k)
    (hsp : C1gSpTwG p Fq k FK φ τ τA τK hs hτ Λ (chartA1 k) (EtArithC1.bInf k) hU) : C1gInfTw p Fq k FK φ τ τA τK hs hτ Λ hU :=
  c1g_red_genH p Fq k FK φ τ τA τK hs hτ Λ (chartA1 k) (EtArithC1.bInf k) hU hsp

end RamanujanPetersson.Degeneration

end

end

-- ===== S4.Def_RP_EtArith_C1b_S5 =====
section

/-!
# S4-EtArith-C1b, (S5) proved: the twisted specialization at `∞` (O1) holds unconditionally

`c1g_S5_at`: `C1gS5G` at `c = p1Chart k s`, `j = chartA1 k`, `y = p1Pt k s` for `s = ∞` (step (a) `c1g_trSep_sig`,
step (b) `c1g_chartPrime_tw`, step (c) `c1g_primeP1_stab`, with `ρ = σ̃_φ ∘ h₀`, `ρ' = pi1Congr hU φ · phiG h₀`).
**`c1g_infTw`**: `C1gInfTw` (O1) for every `hU`, via `c1g_spTwG_of_S5` and `c1g_infTw_of_spTwG`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory
open scoped Pointwise

noncomputable section

namespace RamanujanPetersson.Degeneration

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth
  RamanujanPetersson.EtFinite RamanujanPetersson.Lisse2D RamanujanPetersson.EtArithA RamanujanPetersson.EtArithB2
  RamanujanPetersson.EtArithB2T RamanujanPetersson.AuxSheaf RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtArithP
  RamanujanPetersson.EtLeray RamanujanPetersson.EtArithB1 RamanujanPetersson.EtArithC1
  RamanujanPetersson.EtCompact.RelAlg RamanujanPetersson.EtCompact.RelDat Polynomial

open RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtSpecial
  RamanujanPetersson.EtCompact.GenFld RamanujanPetersson.EtCompact.GenTr RamanujanPetersson.EtCompact.SpecLift

section S5

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
  [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK]
  (φ : Pi1 Fq[X] (RatFunc Fq)) (τ : k ≃+* k) (τA : k[X] ≃+* k[X]) (τK : FK ≃+* FK)
  (hs : ∀ c : FK, sigTA1 p Fq k FK φ (algebraMap FK (maxUnram k[X] FK) c) =
    algebraMap FK (maxUnram k[X] FK) (τK c))
  (hτ : ∀ a : k[X], τK (algebraMap k[X] FK a) = algebraMap k[X] FK (τA a))
  (Λ : Type) [CommRing Λ] [Finite Λ]

attribute [local instance] GenBr.genAlg GenBr.genAlgSep GenBr.genTower

/-- **(O1) proved**: `C1gInfTw` holds (no hypothesis beyond the data of the section and `hU`). -/
theorem c1g_infTw (hU : chartA1 k ≫ (sigP1 τ).hom = (specAut τA).hom ≫ chartA1 k) :
    C1gInfTw p Fq k FK φ τ τA τK hs hτ Λ hU :=
  c1g_infTw_of_spTwG p Fq k FK φ τ τA τK hs hτ Λ hU
    (c1g_spTwG_of_S5 p Fq k FK φ τ τA τK hs hτ Λ hU (c1g_S5_at p Fq k FK φ τ τK hs _ rfl))

end S5

end RamanujanPetersson.Degeneration

end


end


