-- Prove2me | Definitions.hex_c0.hex_b9.Def_RPLib_FX_EC1b_026
-- name    : RPLib_FX_EC1b_026
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T15:30:28.118578+00:00
-- url     : https://prove2.me/theorems/c0b9564a-c8be-5ee8-a146-3abdd2ee124b
-- title:
--   Frobenius-compatible H^1_c curve bridge on A^1, library file 026
-- statement:
--   File 026 of the library for the Frobenius-compatible $H^1_c$ curve bridge on $\mathbb A^1$: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_C1b_S5c`: S4-EtArith-C1b, (S5) step (c): a stabiliser of `P_∞` on `K_U` gives a stabiliser of `primeInf`
--   * `S4.Def_RP_EtArith_C1b_S5`: S4-EtArith-C1b, (S5) proved: the twisted specialization at `∞` (O1) holds unconditionally
--
--   **Formalization note.** One file of a library formalizing the Frobenius compatibility of the $H^1_c$ curve bridge on $\mathbb A^1$ over $\overline{\mathbb F}_q$ (`frobBr_A1_uncond`): for a lisse Weil sheaf $\mathcal G$ on $\mathbb A^1$, the identification of $H^1_c(\mathbb A^1, \mathcal G)$ with the compactly supported $H^1$ of the $\pi_1$-representation (boundary inertia at $\infty$) carries the arithmetic Frobenius to the $\pi_1$-model Frobenius, once the boundary datum at $\infty$ is transported by the twisted specialization at infinity (`c1g_infTw`, Weil II 1.1.10 / SGA 4 1/2 Rapport 1.6). It builds on the published libraries `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtArith*`, `RPLib_FX_MoA_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980), 1.1.10; P. Deligne, Cohomologie etale (SGA 4 1/2), Rapport, 1.6 (Frobenius and the trace formula on a curve); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_14.hex_ea.Def_RPLib_FX_EC1b_005
import Definitions.hex_4f.hex_35.Def_RPLib_FX_EC1b_009
import Definitions.hex_57.hex_d4.Def_RPLib_FX_EC1b_021

/-!
# Frobenius-compatible H^1_c curve bridge on A^1, library file 026

Declarations of the formalization of the boundary sigma-transport on A^1 (Weil II 1.1.10, SGA 4 1/2 Rapport
1.6, in the pi1 model): the twisted specialization at infinity holds, so the curve bridge
H^1_c(A^1, G) = H^1_c of the pi1 representation intertwines the arithmetic Frobenius with the pi1-model Frobenius,
re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_EtArith*_*, RPLib_FX_MoA_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArith_C1b_S5c`: S4-EtArith-C1b, (S5) step (c): a stabiliser of `P_∞` on `K_U` gives a stabiliser of `primeInf`
* `S4.Def_RP_EtArith_C1b_S5`: S4-EtArith-C1b, (S5) proved: the twisted specialization at `∞` (O1) holds unconditionally
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_C1b_S5c =====
section

/-!
# S4-EtArith-C1b, (S5) step (c): a stabiliser of `P_∞` on `K_U` gives a stabiliser of `primeInf`

`c1g_primeInf_stab`: a ring automorphism `ρ` of `K_U` that is `ι`-compatible with `ρ' ∈ π₁(𝔽_q(T))`, semilinear on the
chart algebra `k[X]` (through `mapEquiv τ`) and preserves the chart prime `P_∞`, gives `ρ' • primeInf = primeInf`.
`ρ` need not be `K`-linear (this is the arithmetic case `ρ = σ̃_φ ∘ h₀`).
`c1g_primeP1_stab`: the same for `primeP1` (chart algebra `iotaP1 j ∞` set up inside the proof), with the
stabiliser of `P_∞` supplied by an `S`-twisted stabiliser on the chart (`c1g_chartPrime_tw`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.Degeneration

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Inert
  RamanujanPetersson.EtCompact.GenFld RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtPi1Geo
  RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.SpecLift RamanujanPetersson.EtArithB1
  RamanujanPetersson.EtCompact.GenTr
  Polynomial CurveCoh Places
open scoped Pointwise

attribute [local instance] GenBr.genAlg GenBr.genAlgSep GenBr.genTower

section S5c

end S5c

section S5cP

variable {k : Type} [Field k] [IsAlgClosed k] {A : Type} [CommRing A] [IsDomain A] (K : Type) [Field K]
  [Algebra A K] [IsFractionRing A K] (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j]
  (Fq : Type) [Field Fq] [DecidableEq (RatFunc Fq)] [Algebra Fq k]
  (ι : maxUnram A K ≃+* MF Fq)
  (hgen : ∀ a : Polynomial k, IsIntegral (Rinf Fq (RatFunc Fq)) (ι (chartM K j a)))
  (hev : ∀ s : Fq[X], ι (chartM K j (s.map (algebraMap Fq k))) =
    algebraMap (Rinf Fq (RatFunc Fq)) (MF Fq) (phiR Fq s))

set_option synthInstance.maxHeartbeats 400000 in
/-- **`ρ' • primeP1 = primeP1`** from an `S`-twisted stabiliser `g` at `p1Pt ∞` (`sU ∘ sepP1 = sepP1 ∘ S`,
`emb ∘ ρ = sU ∘ θ_∞(g) ∘ emb`, `ι ∘ ρ = ρ' ∘ ι`, `ρ ∘ chartM = chartM ∘ mapEquiv τ`). -/
theorem c1g_primeP1_stab (τ : k ≃+* k)
    (S : SeparableClosure (GenBr.genField (Polynomial k)) ≃+* SeparableClosure (GenBr.genField (Polynomial k)))
    (hS : ∀ a : Polynomial k, S (iotaG (Polynomial k) a) = iotaG (Polynomial k) (Polynomial.mapEquiv τ a))
    (g : Gal (GenBr.genPt (Polynomial k)))
    (hg : ∀ b, b ∈ PP (Polynomial k) (p1Pt k (P1.infPt k)) ↔
      galB (conj (Polynomial k) g) b ∈ c1gP1 (Polynomial k) (Polynomial.mapEquiv τ) S hS (p1Pt k (P1.infPt k)))
    (sU : SeparableClosure (GenBr.genField A) ≃+* SeparableClosure (GenBr.genField A))
    (hsU : ∀ z, sU (sepP1 j (P1.infPt k) z) = sepP1 j (P1.infPt k) (S z))
    (ρ : maxUnram A K ≃+* maxUnram A K)
    (hρ : ∀ x, GenBr.emb A K (SeparableClosure (GenBr.genField A)) (ρ x) =
      sU (thetaP1 j (P1.infPt k) g (GenBr.emb A K (SeparableClosure (GenBr.genField A)) x)))
    (ρ' : Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq)) (hι : ∀ y, ι (ρ y) = ρ' (ι y))
    (hρa : ∀ a, ρ (chartM K j a) = chartM K j (Polynomial.mapEquiv τ a)) :
    ρ' • primeP1 K j Fq ι hgen hev = primeP1 K j Fq ι hgen hev := by
  letI : Algebra (Polynomial k) (GenBr.genField A) := (iotaP1 j (P1.infPt k)).toAlgebra
  letI : Algebra (Polynomial k) K := ((GenBr.fracIso A K).symm.toRingHom.comp (iotaP1 j (P1.infPt k))).toAlgebra
  letI : Algebra (Polynomial k) (maxUnram A K) :=
    ((algebraMap K (maxUnram A K)).comp (algebraMap (Polynomial k) K)).toAlgebra
  letI : Algebra (Polynomial k) (SeparableClosure (GenBr.genField A)) :=
    ((algebraMap (GenBr.genField A) (SeparableClosure (GenBr.genField A))).comp (iotaP1 j (P1.infPt k))).toAlgebra
  haveI : IsScalarTower (Polynomial k) K (maxUnram A K) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower (Polynomial k) K (SeparableClosure (GenBr.genField A)) :=
    IsScalarTower.of_algebraMap_eq fun a => congrArg (algebraMap (GenBr.genField A)
      (SeparableClosure (GenBr.genField A))) ((GenBr.fracIso A K).apply_symm_apply (iotaP1 j (P1.infPt k) a)).symm
  haveI : IsScalarTower (Polynomial k) (GenBr.genField A) (SeparableClosure (GenBr.genField A)) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact c1g_primeInf_stab K j (fun a => (iotaP1_spec j (P1.infPt k) a).symm) Fq ι hgen hev τ ρ ρ' hι hρa
    (c1g_chartPrime_tw K j (P1.infPt k) (fun a => (iotaP1_spec j (P1.infPt k) a).symm) (Polynomial.mapEquiv τ)
      S hS g hg sU hsU ρ hρ)

end S5cP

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

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth RamanujanPetersson.EtFinite RamanujanPetersson.Lisse2D RamanujanPetersson.EtArithA RamanujanPetersson.EtArithB2T RamanujanPetersson.AuxSheaf RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtArithP RamanujanPetersson.EtLeray RamanujanPetersson.EtArithB1 RamanujanPetersson.EtArithC1 RamanujanPetersson.EtCompact.RelAlg RamanujanPetersson.EtCompact.RelDat Polynomial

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

/-- **(S5)** at `∞`: a twisted stabiliser `g` gives `(pi1Congr hU φ · phiG (genToPi1 (genGal g))) • primeA1 =
primeA1`. -/
theorem c1g_S5_at (s : P1 k) (hsI : s = P1.infPt k) [Nonempty (pullback (p1Chart k s) (chartA1 k) : Scheme.{0})] :
    C1gS5G p Fq k FK φ τ τK hs (p1Chart k s) (chartA1 k) (p1Pt k s) := by
  subst hsI
  intro S hS eB ℓη _ H1 H0 g hg
  have hsU : ∀ z, sLift k[X] FK (sigTA1 p Fq k FK φ) τK hs (sepP1 (chartA1 k) (P1.infPt k) z) =
      sepP1 (chartA1 k) (P1.infPt k) (S z) := fun z =>
    c1g_trSep_sig k[X] k[X] (pullback.fst (p1Chart k (P1.infPt k)) (chartA1 k))
      (pullback.snd (p1Chart k (P1.infPt k)) (chartA1 k)) _ (genEta_fst _ _ _ _) (genEta_snd _ _ _ _) ℓη S
      (sLift k[X] FK (sigTA1 p Fq k FK φ) τK hs) H0 H1 z
  change (Lefschetz.pi1Congr (EtPi1Geo.hU Fq) φ * EtPi1Geo.phiG p Fq k FK
      (GenBr.genToPi1 k[X] FK (thetaP1 (chartA1 k) (P1.infPt k) g))) • EtPi1Geo.primeA1 p Fq k FK =
    EtPi1Geo.primeA1 p Fq k FK
  set h0 := GenBr.genToPi1 k[X] FK (thetaP1 (chartA1 k) (P1.infPt k) g) with hh0
  let ρ : maxUnram k[X] FK ≃+* maxUnram k[X] FK := h0.toRingEquiv.trans (sigTA1 p Fq k FK φ)
  have hρ : ∀ x, GenBr.emb k[X] FK (SeparableClosure (GenBr.genField k[X])) (ρ x) =
      sLift k[X] FK (sigTA1 p Fq k FK φ) τK hs (thetaP1 (chartA1 k) (P1.infPt k) g
        (GenBr.emb k[X] FK (SeparableClosure (GenBr.genField k[X])) x)) := fun x => by
    show GenBr.genEmb k[X] FK (sigTA1 p Fq k FK φ (h0 x)) = _
    rw [← sLift_genEmb k[X] FK (sigTA1 p Fq k FK φ) τK hs]
    congr 1
    exact GenBr.emb_toPi1 k[X] FK _ _ _ x
  have hι : ∀ y, EtPi1Geo.iotaR p Fq k FK (ρ y) = (Lefschetz.pi1Congr (EtPi1Geo.hU Fq) φ *
      EtPi1Geo.phiG p Fq k FK h0) (EtPi1Geo.iotaR p Fq k FK y) := fun y => by
    show EtPi1Geo.iotaR p Fq k FK (sigTA1 p Fq k FK φ (h0 y)) = _
    rw [AlgEquiv.mul_apply, EtPi1Geo.phiG_apply, ← EtPi1Geo.hrA1, EtPi1Geo.iotaR_eq, EtPi1Geo.iotaR_eq,
      sigTA1_apply, RingEquiv.apply_symm_apply, Lefschetz.pi1Congr_apply, Lefschetz.pi1CongrEquiv_conj]
  have key : ∀ c : FK, GenBr.genEmb k[X] FK (ρ (algebraMap FK (maxUnram k[X] FK) c)) =
      sLift k[X] FK (sigTA1 p Fq k FK φ) τK hs (algebraMap (GenBr.genField k[X])
        (SeparableClosure (GenBr.genField k[X])) (GenBr.fracIso k[X] FK c)) := fun c => by
    show GenBr.genEmb k[X] FK (sigTA1 p Fq k FK φ (h0 (algebraMap FK (maxUnram k[X] FK) c))) = _
    rw [AlgEquiv.commutes, ← sLift_genEmb k[X] FK (sigTA1 p Fq k FK φ) τK hs, GenBr.genEmb_algebraMap]
  have hρa : ∀ a, ρ (EtPi1Geo.chartM FK (chartA1 k) a) =
      EtPi1Geo.chartM FK (chartA1 k) (Polynomial.mapEquiv τ a) := fun a => by
    apply (GenBr.genEmb k[X] FK).injective
    show GenBr.genEmb k[X] FK (ρ (algebraMap FK (maxUnram k[X] FK) ((GenBr.fracIso k[X] FK).symm
        (iotaP1 (chartA1 k) (P1.infPt k) a)))) = GenBr.genEmb k[X] FK (algebraMap FK (maxUnram k[X] FK)
          ((GenBr.fracIso k[X] FK).symm (iotaP1 (chartA1 k) (P1.infPt k) (Polynomial.mapEquiv τ a))))
    rw [key, GenBr.genEmb_algebraMap, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply,
      ← c1g_sepP1_iotaG, ← c1g_sepP1_iotaG, hsU, hS]
  exact c1g_primeP1_stab FK (chartA1 k) Fq (EtPi1Geo.iotaR p Fq k FK) (EtPi1Geo.hgenA p Fq k FK)
    (EtPi1Geo.hevA p Fq k FK) τ S hS g hg _ hsU ρ hρ _ hι hρa

end S5

end RamanujanPetersson.Degeneration

end


end


