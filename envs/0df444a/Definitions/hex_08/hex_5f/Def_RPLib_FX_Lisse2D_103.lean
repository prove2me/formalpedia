-- Prove2me | Definitions.hex_08.hex_5f.Def_RPLib_FX_Lisse2D_103
-- name    : RPLib_FX_Lisse2D_103
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T11:17:08.898057+00:00
-- url     : https://prove2.me/theorems/085f634b-17fe-5bb1-a95b-91a3eb201f8e
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 103
-- statement:
--   File 103 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_RelPhi`: S4-EtCompact, O9c assembly A4: the map `Φ : H¹(P¹, j_! G) → H¹_c(π₁, {I_b}; G_η̄)`
--   * `S4.Def_RP_EtCompact_RelIso2`: S4-EtCompact, O9c assembly A7g (RelIso2): lifting lemmas for surjectivity
--   * `S4.Def_RP_Lefschetz_PtE`: S4-Lefschetz, L5c4b: a block cover `E` inside a finite level `L`, and the per-point block count
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_a0.hex_a5.Def_RPLib_FX_Lisse2D_097
import Definitions.hex_ac.hex_37.Def_RPLib_FX_Lisse2D_098
import Definitions.hex_f5.hex_e7.Def_RPLib_FX_Lisse2D_099

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 103

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_RelPhi`: S4-EtCompact, O9c assembly A4: the map `Φ : H¹(P¹, j_! G) → H¹_c(π₁, {I_b}; G_η̄)`
* `S4.Def_RP_EtCompact_RelIso2`: S4-EtCompact, O9c assembly A7g (RelIso2): lifting lemmas for surjectivity
* `S4.Def_RP_Lefschetz_PtE`: S4-Lefschetz, L5c4b: a block cover `E` inside a finite level `L`, and the per-point block count
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_RelPhi =====
section

/-!
# S4-EtCompact, O9c assembly A4: the map `Φ : H¹(P¹, j_! G) → H¹_c(π₁, {I_b}; G_η̄)`

With `X₁ := (bdSC j G).X₁` (`= j_! j^* j_* G`) and the injective presentation `0 → X₁ → I → I/X₁ → 0`:

(`cls`, `relD_congr`: `Def_RP_EtCompact_RelCls`)
* **`Phi`** `e := Φ₀ (some s with cls s = e)`, **`Phi_cls`**, **`Phi_add`**, `PhiHom`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtCompact.RelDat

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.GenTr RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.SpPr
  RamanujanPetersson.EtCompact.BdSeq

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] {G : EtSh Λ (Spec (CommRingCat.of A))}

variable (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] [IsIntegrallyClosed A] (hG : IsLisse Λ G)

/-- **`Φ` as an additive map** `H¹(P¹, X₁) →+ H¹_c(π₁, {I_b}; G_η̄)`. -/
def PhiHom : H Λ (bdSC j G).X₁ 1 →+
    CurveCoh.H1c (EssSurj.fibRep A K G hG) ⊤ (fun b : Bd j => Inert.inertP1 K j b.1) :=
  AddMonoidHom.mk' (Phi j K hG) (Phi_add j K hG)

end RamanujanPetersson.EtCompact.RelDat

end

end

-- ===== S4.Def_RP_EtCompact_RelIso2 =====
section

/-!
# S4-EtCompact, O9c assembly A7g (RelIso2): lifting lemmas for surjectivity

* `sq2_pre`, `toQ_one_eq_zero`, `exists_phi_sub`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtCompact.RelDat

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.GenTr RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.SpPr
  RamanujanPetersson.EtCompact.BdSeq

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] {G : EtSh Λ (Spec (CommRingCat.of A))}

variable (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] [IsIntegrallyClosed A] (hG : IsLisse Λ G)

variable [IsNoetherianRing A]

omit [IsNoetherianRing A] in
/-- `Φ (bdδ z) = bdryToH1c β` when `α₁ z = -(v⁻¹ • β)`. -/
theorem sq2_pre (z : H Λ (bdQ j G) 0)
    (β : CurveCoh.bdryInv (EssSurj.fibRep A K G hG) ⊤ (fun b : Bd j => Inert.inertP1 K j b.1))
    (hz : alpha1 j K hG z = -(Ring.inverse (vS Λ j) • β)) :
    Phi j K hG (bdδ j G 0 z) = CurveCoh.bdryToH1c (EssSurj.fibRep A K G hG) ⊤
      (fun b : Bd j => Inert.inertP1 K j b.1) β := by
  rw [sq2, hz, map_neg, map_smul, smul_neg, neg_neg, smul_smul, Ring.mul_inverse_cancel _ (vS_isUnit j), one_smul]

end RamanujanPetersson.EtCompact.RelDat

end

end

-- ===== S4.Def_RP_Lefschetz_PtE =====
section

/-!
# S4-Lefschetz, L5c4b: a block cover `E` inside a finite level `L`, and the per-point block count

* `mem_range_thetaE_iff_fix`: `range thetaE` = the automorphisms of `K_U` fixing `E` pointwise;
* `resPt_mem_fix_iff`: `resPt x ∈ Gal(L/E) ↔ x` fixes `E`;
* `rfixE`: the `Gal(L/E)`-invariants of the integral closure of `R_fin` in `L`; `rfixEquiv : R_E ≃+* rfixE`;
* `kcInc`, `toStar`, `kappaE`: the constants of `E` in `K_U`, in `kStar`, in `rfixE`;
* `frob_apply_kStar`: a normalized Frobenius acts on `kStar` as `x ↦ x^Q`;
* `hGH_ptE`, `hcond_ptE`, `hRpG_ptE`, `hRpD_ptE`: the hypotheses of `card_fixed_blk_lift`;
* `card_pt_blk`: the `k_E`-points of `R_E` over a point `u` of `U` = `#{p ∈ π(Γ) | (p a)⁻¹ π(F_u) (p a) = γ}`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open Places GalCover CurveCoh CP4a

section PtE

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]

variable {K}

section RFix

end RFix

section Hyp

variable {p e : ℕ} [Fact p.Prime] [CharP K p] (hq : Fintype.card Fq = p ^ e)
variable {E L : IntermediateField K (AlgebraicClosure K)} [FiniteDimensional K E] [Algebra.IsSeparable K E]

variable (hEL : E ≤ L) [FiniteDimensional K L] [IsGalois K L]

variable (hE : E ≤ maxUnram Fq[X] K) (hLU : L ≤ maxUnram (Rfin Fq K) K)
variable {Gf : Type} [Group Gf] [Fintype Gf] (π : Pi1 (Rfin Fq K) K →* Gf)
variable {φ c0 : Pi1 (Rfin Fq K) K} (hφ : IsFrobLift (Rfin Fq K) K (Fintype.card Fq) φ)
  (hc0 : c0 ∈ pi1geo (Rfin Fq K) K (Fintype.card Fq)) {m : ℕ} (hm : 0 < m)
  [NeZero ((Fintype.card Fq ^ m) ^ Fintype.card Gf - 1)] {ζ : maxUnram (Rfin Fq K) K}
  (hζ : IsPrimitiveRoot ζ ((Fintype.card Fq ^ m) ^ Fintype.card Gf - 1))
  (hblk : ∀ τ, τ ∈ (thetaE Fq K E hE).range ↔ τ ∈ blkH π (c0⁻¹ * φ⁻¹ ^ m) ζ hζ)

set_option maxHeartbeats 2000000 in
include hφ hc0 hm hblk in
/-- **The block count at one point `u`** (for `E ⊆ L`): the `Fr`-fixed points of `rfixE` over `u` with the
normalization on `k_E` are counted by `#{p ∈ π(Γ) | (p a)⁻¹ π(F) (p a) = γ}`. -/
theorem card_pt_blk (hLun : IsUnramifiedSub (Rfin Fq K) K L)
    (hLπ : ∀ σ : Pi1 (Rfin Fq K) K, (∀ y : maxUnram (Rfin Fq K) K, (y : AlgebraicClosure K) ∈ L → σ y = y) →
      σ ∈ π.ker)
    {n : ℕ} (hcard : Fintype.card (Kc Fq E) = Fintype.card Fq ^ m) (hmn : m ∣ n) (hQ : 1 < p ^ (e * n))
    (hζn : ζ ∈ kStar (Rfin Fq K) K hq n) {a γ : Gf} (hπg : π (c0⁻¹ * φ⁻¹ ^ m) = a * γ⁻¹ * a⁻¹)
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] (Fr : Ω →+* Ω) (hFr : ∀ z, Fr z = z ^ (Fintype.card Fq ^ m))
    (ιS : kStar (Rfin Fq K) K hq n →+* Ω) (u : Rfin Fq K →+* Ω) (hu : Fr.comp u = u)
    (w : proChart (Rfin Fq K) K (Rfin Fq K) →+* Ω) (F : Pi1 (Rfin Fq K) K)
    (hwu : w.comp (algebraMap (Rfin Fq K) _) = u) (hwF : ∀ b, w (F • b) = Fr (w b))
    (hwι : ∀ x, w (incStar (Rfin Fq K) K hq n hQ x) = ιS x) :
    Finite {v : rfixE Fq hEL →+* Ω // (v.comp (algebraMap (Rfin Fq K) _) = u ∧ Fr.comp v = v) ∧
        ∀ c, v (kappaE Fq hEL c) = ιS (toStar Fq hq (hEL.trans hLU) hcard hmn c)} ∧
    Nat.card {v : rfixE Fq hEL →+* Ω // (v.comp (algebraMap (Rfin Fq K) _) = u ∧ Fr.comp v = v) ∧
        ∀ c, v (kappaE Fq hEL c) = ιS (toStar Fq hq (hEL.trans hLU) hcard hmn c)} =
      Nat.card {p : Gf // p ∈ (pi1geo (Rfin Fq K) K (Fintype.card Fq)).map π ∧ (p * a)⁻¹ * π F * (p * a) = γ} := by
  haveI hG := isGaloisGroup_ptE Fq (L := L)
  haveI : SMulCommClass (L ≃ₐ[K] L) (Rfin Fq K) (integralClosure (Rfin Fq K) L) := hG.commutes
  haveI : Algebra.IsInvariant (Rfin Fq K) (integralClosure (Rfin Fq K) L) (L ≃ₐ[K] L) := hG.isInvariant
  haveI hGC := isGaloisGroup_rfixE Fq hEL
  haveI : SMulCommClass (galLE hEL) (rfixE Fq hEL) (integralClosure (Rfin Fq K) L) := hGC.commutes
  haveI : Algebra.IsInvariant (rfixE Fq hEL) (integralClosure (Rfin Fq K) L) (galLE hEL) := hGC.isInvariant
  haveI := faithfulSMul_rfixE Fq hEL
  haveI : Module.Finite (Rfin Fq K) (integralClosure (Rfin Fq K) L) :=
    IsIntegralClosure.finite (Rfin Fq K) K L (integralClosure (Rfin Fq K) L)
  have hq2 : 2 ≤ Fintype.card Fq := Fintype.one_lt_card
  have hQm : 1 < Fintype.card Fq ^ m := Nat.one_lt_pow hm.ne' hq2
  have hfinu : (Set.range u).Finite := (finite_setOf_pow_eq (F := Ω) hQm).subset (by
    rintro _ ⟨a', rfl⟩
    have h1 := RingHom.congr_fun hu a'
    rw [RingHom.comp_apply, hFr] at h1
    exact h1)
  have hfin := hfin_gen (A := Rfin Fq K) (B := integralClosure (Rfin Fq K) L) u hfinu
  have hw0 : (w.comp (jPt (Rfin Fq K) K hLU)).comp (algebraMap (Rfin Fq K) _) = u := by
    ext a'
    show w (jPt (Rfin Fq K) K hLU (algebraMap (Rfin Fq K) _ a')) = u a'
    rw [jPt_algebraMap]
    exact RingHom.congr_fun hwu a'
  have hF : ∀ b, Fr ((w.comp (jPt (Rfin Fq K) K hLU)) b) =
      (w.comp (jPt (Rfin Fq K) K hLU)) (resPt (Rfin Fq K) K hLU F • b) := by
    intro b
    show Fr (w (jPt (Rfin Fq K) K hLU b)) = w (jPt (Rfin Fq K) K hLU (resPt (Rfin Fq K) K hLU F • b))
    rw [jPt_smul]
    exact (hwF _).symm
  have hker : ∀ σ, resPt (Rfin Fq K) K hLU σ = 1 → π σ = 1 := fun σ hσ =>
    (MonoidHom.mem_ker).1 (hLπ σ (fix_of_resPt_eq_one hLU hσ))
  have hFζ : F ζ = ζ ^ (Fintype.card Fq ^ m) := frob_apply_kStar Fq hq hQ Fr hFr ιS w F hwF hwι ζ hζn
  have keyF := finite_fixed_ptRes_pred (A := Rfin Fq K) (B := integralClosure (Rfin Fq K) L) (C := rfixE Fq hEL)
    (G := L ≃ₐ[K] L) (Ω := Ω) (galLE hEL)
  have key := card_fixed_blk_lift (A := Rfin Fq K) (B := integralClosure (Rfin Fq K) L) (C := rfixE Fq hEL)
    (G := L ≃ₐ[K] L) (Ω := Ω) (galLE hEL)
  exact ⟨keyF hLun Fr u hfin _ hw0 (resPt (Rfin Fq K) K hLU F) hF
      (fun v => ∀ c, v (kappaE Fq hEL c) = ιS (toStar Fq hq (hEL.trans hLU) hcard hmn c)),
    key hLun Fr u hfin _ hw0 (resPt (Rfin Fq K) K hLU) (resPt_surjective _ _ hLU) π hker F hF
      (fun v => ∀ c, v (kappaE Fq hEL c) = ιS (toStar Fq hq (hEL.trans hLU) hcard hmn c))
      (pi1geo (Rfin Fq K) K (Fintype.card Fq))
      (fun y hy c => hRpG_ptE Fq hq hEL hLU hm hcard hmn hQ ιS w hwι y hy c)
      (hRpD_ptE Fq hq hEL hE hLU π hφ hc0 hm hζ hblk hcard hmn hQ ιS w hwι)
      (fun y hy => hGH_ptE Fq hEL hE hLU π hφ hc0 hm hζ hblk y hy) a γ
      (fun y hy => hcond_ptE Fq hEL hE hLU π hφ hc0 hm hζ hblk hπg F hFζ y hy)⟩

end Hyp

end PtE

end

end Lefschetz
end RamanujanPetersson


end


