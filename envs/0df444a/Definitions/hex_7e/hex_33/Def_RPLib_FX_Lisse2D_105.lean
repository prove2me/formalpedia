-- Prove2me | Definitions.hex_7e.hex_33.Def_RPLib_FX_Lisse2D_105
-- name    : RPLib_FX_Lisse2D_105
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T11:23:22.082973+00:00
-- url     : https://prove2.me/theorems/7e334141-27ec-533c-9926-5d4bdf1e6480
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 105
-- statement:
--   File 105 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_RelPhi`: S4-EtCompact, O9c assembly A4: the map `Φ : H¹(P¹, j_! G) → H¹_c(π₁, {I_b}; G_η̄)`
--   * `S4.Def_RP_EtCompact_RelIso1`: S4-EtCompact, O9c assembly A7f (RelIso1): five lemma, injectivity
--   * `S4.Def_RP_Lefschetz_PtAsm`: S4-Lefschetz, L5c4c: the `k_E`-points of a block cover `E`, summed over the points of `U`
--   * `S4.Def_RP_PerfectCx`: S4-PD umbrella: the perfect complex and the cone in the S3 chart
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_40.hex_0a.Def_RPLib_FX_Lisse2D_100
import Definitions.hex_ff.hex_1c.Def_RPLib_FX_Lisse2D_101
import Definitions.hex_08.hex_5f.Def_RPLib_FX_Lisse2D_103

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 105

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_RelPhi`: S4-EtCompact, O9c assembly A4: the map `Φ : H¹(P¹, j_! G) → H¹_c(π₁, {I_b}; G_η̄)`
* `S4.Def_RP_EtCompact_RelIso1`: S4-EtCompact, O9c assembly A7f (RelIso1): five lemma, injectivity
* `S4.Def_RP_Lefschetz_PtAsm`: S4-Lefschetz, L5c4c: the `k_E`-points of a block cover `E`, summed over the points of `U`
* `S4.Def_RP_PerfectCx`: S4-PD umbrella: the perfect complex and the cone in the S3 chart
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

theorem PhiHom_apply (e : H Λ (bdSC j G).X₁ 1) : PhiHom j K hG e = Phi j K hG e := rfl

end RamanujanPetersson.EtCompact.RelDat

end

end

-- ===== S4.Def_RP_EtCompact_RelIso1 =====
section

/-!
# S4-EtCompact, O9c assembly A7f (RelIso1): five lemma, injectivity

* `phi_eq_zero`, **`phi_injective`**.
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

theorem phi_injective (S : Finset (P1 k)) (hS : ∀ y, y ∈ S ↔ y ∉ Set.range j)
    (hη : P1.genPt k ∈ Set.range j) :
    Function.Injective (Phi j K hG) := fun e e' h =>
  sub_eq_zero.1 (phi_eq_zero j K hG S hS hη _ (by
    rw [← PhiHom_apply, map_sub, PhiHom_apply, PhiHom_apply, h, sub_self]))

end RamanujanPetersson.EtCompact.RelDat

end

end

-- ===== S4.Def_RP_Lefschetz_PtAsm =====
section

/-!
# S4-Lefschetz, L5c4c: the `k_E`-points of a block cover `E`, summed over the points of `U`

* `pow_pow_fix`, `coe_algebraMap_kc`, `toStar_algebraMap_ptA`, `algebraMap_rfixE_fq`: compatibilities;
* `rfixHomEquiv`, `card_fixed_rfin_eq`: `k_E`-points of `R_E` = normalized `Fr`-fixed points of `rfixE`;
* `card_rfin_eq_sum`: `#R_E(k_E) = Σ_{u ∈ S} #{p ∈ π(Γ) | (p a)⁻¹ π(F_u) (p a) = γ}` for the `F_{q^m}`-points `S` of `U`
  (normalized by `ιS` on `𝔽_q`) and normalized Frobenius elements `F_u`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open Places GalCover CurveCoh CP4a

section PtAsm

end PtAsm

section Main

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {K : Type} [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable {p e : ℕ} [Fact p.Prime] [CharP K p] (hq : Fintype.card Fq = p ^ e)

set_option maxHeartbeats 2000000 in
/-- **L5c4c: the `k_E`-points of a block cover, summed over the points of `U`.** For `E ⊆ K_U` finite separable
over `K` with constant field `k_E` of degree `m` (`hcard`) and `Gal(K_U/E)` the block group `blkH` (`hblk`), the
`k_E`-points of `R_E` number `Σ_{u ∈ S} #{p ∈ π(Γ) | (p a)⁻¹ π(F_u) (p a) = γ}`, where `S` is the set of
`Fr`-fixed points `u : R_fin → Ω` restricting to `ιS` on `𝔽_q`, and `F_u` are normalized Frobenius elements. -/
theorem card_rfin_eq_sum (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E]
    [Algebra.IsSeparable K E] (hE : E ≤ maxUnram Fq[X] K) {Gf : Type} [Group Gf] [Fintype Gf]
    (π : Pi1 (Rfin Fq K) K →* Gf) (hπ : IsOpen (π.ker : Set (Pi1 (Rfin Fq K) K)))
    {φ c0 : Pi1 (Rfin Fq K) K} (hφ : IsFrobLift (Rfin Fq K) K (Fintype.card Fq) φ)
    (hc0 : c0 ∈ pi1geo (Rfin Fq K) K (Fintype.card Fq)) {m : ℕ} (hm : 0 < m)
    [NeZero ((Fintype.card Fq ^ m) ^ Fintype.card Gf - 1)] {ζ : maxUnram (Rfin Fq K) K}
    (hζ : IsPrimitiveRoot ζ ((Fintype.card Fq ^ m) ^ Fintype.card Gf - 1))
    (hblk : ∀ τ, τ ∈ (thetaE Fq K E hE).range ↔ τ ∈ blkH π (c0⁻¹ * φ⁻¹ ^ m) ζ hζ)
    (hcard : Fintype.card (Kc Fq E) = Fintype.card Fq ^ m) {n : ℕ} (hmn : m * Fintype.card Gf ∣ n)
    (hQ : 1 < p ^ (e * n)) {a γ : Gf} (hπg : π (c0⁻¹ * φ⁻¹ ^ m) = a * γ⁻¹ * a⁻¹)
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] (Fr : Ω →+* Ω) (hFr : ∀ z, Fr z = z ^ (Fintype.card Fq ^ m))
    (ιS : kStar (Rfin Fq K) K hq n →+* Ω) (S : Finset (Rfin Fq K →+* Ω))
    (hS : ∀ u, u ∈ S ↔ (u.comp (algebraMap Fq (Rfin Fq K)) = ιS.comp (algebraMap Fq (kStar (Rfin Fq K) K hq n)) ∧
      Fr.comp u = u))
    (Fu : (Rfin Fq K →+* Ω) → Pi1 (Rfin Fq K) K)
    (hFu : ∀ u ∈ S, ∃ w : proChart (Rfin Fq K) K (Rfin Fq K) →+* Ω,
      w.comp (algebraMap (Rfin Fq K) _) = u ∧ (∀ b, w (Fu u • b) = Fr (w b)) ∧
        ∀ x, w (incStar (Rfin Fq K) K hq n hQ x) = ιS x) :
    Nat.card (Rfin (Kc Fq E) E →ₐ[Kc Fq E] Kc Fq E) =
      ∑ u ∈ S, Nat.card {p : Gf // p ∈ (pi1geo (Rfin Fq K) K (Fintype.card Fq)).map π ∧
        (p * a)⁻¹ * π (Fu u) * (p * a) = γ} := by
  classical
  have hq2 : 2 ≤ Fintype.card Fq := Fintype.one_lt_card
  have hmn' : m ∣ n := dvd_trans (dvd_mul_right m _) hmn
  have hζn : ζ ∈ kStar (Rfin Fq K) K hq n := by
    rw [mem_kStar]
    obtain ⟨t, rfl⟩ := hmn
    have hQ1 : 1 ≤ (Fintype.card Fq ^ m) ^ Fintype.card Gf :=
      Nat.one_le_pow _ _ (pow_pos (lt_of_lt_of_le two_pos hq2) m)
    rw [pow_mul, pow_mul]
    exact pow_pow_fix (prim_pow_fix hQ1 hζ) t
  have hfg : E.FG := by
    apply IntermediateField.fg_of_fg_toSubalgebra
    apply Subalgebra.fg_of_fg_toSubmodule
    exact (Submodule.fg_iff_finiteDimensional _).mpr ‹FiniteDimensional K E›
  obtain ⟨t, htfin, hadj⟩ := IntermediateField.fg_def.mp hfg
  obtain ⟨L, hL, hadjL, hLπ⟩ := exists_unramSet_fix (Rfin Fq K) K π.ker hπ htfin.toFinset (fun x hx => by
    have hxt : x ∈ t := by simpa using hx
    have hxE : x ∈ E := by
      rw [← hadj]
      exact IntermediateField.subset_adjoin K t hxt
    exact le_maxUnram_rfin_ptE Fq K hE hxE)
  rw [Set.Finite.coe_toFinset, hadj] at hadjL
  haveI : FiniteDimensional K L := hL.1
  haveI : IsGalois K L := hL.2.1
  have hLU : L ≤ maxUnram (Rfin Fq K) K := le_maxUnram_of_mem hL
  have hEU : E ≤ maxUnram (Rfin Fq K) K := hadjL.trans hLU
  have h1 := card_algHom_eq_fixed (k := Kc Fq E) (R := Rfin (Kc Fq E) E) (Ω := Ω)
    (ιS.comp (toStar Fq hq hEU hcard hmn'))
  have h2 := card_fixed_rfin_eq Fq hadjL Ω hcard Fr hFr (ιS.comp (toStar Fq hq hEU hcard hmn'))
  refine h1.trans (h2.trans ?_)
  have hs : ∀ v : rfixE Fq hadjL →+* Ω,
      (Fr.comp v = v ∧ ∀ c, v (kappaE Fq hadjL c) = (ιS.comp (toStar Fq hq hEU hcard hmn')) c) →
        v.comp (algebraMap (Rfin Fq K) (rfixE Fq hadjL)) ∈ S := by
    rintro v ⟨hv1, hv2⟩
    rw [hS]
    refine ⟨RingHom.ext fun c => ?_, ?_⟩
    · show v (algebraMap (Rfin Fq K) (rfixE Fq hadjL) (algebraMap Fq (Rfin Fq K) c)) =
        ιS (algebraMap Fq (kStar (Rfin Fq K) K hq n) c)
      rw [algebraMap_rfixE_fq Fq hadjL c, hv2, RingHom.comp_apply, toStar_algebraMap_ptA Fq hq hEU hcard hmn' c]
    · rw [← RingHom.comp_assoc, hv1]
  have hfib : ∀ u, Finite {v : rfixE Fq hadjL →+* Ω // v.comp (algebraMap (Rfin Fq K) (rfixE Fq hadjL)) = u ∧
      (Fr.comp v = v ∧ ∀ c, v (kappaE Fq hadjL c) = (ιS.comp (toStar Fq hq hEU hcard hmn')) c)} := by
    intro u
    by_cases hu : u ∈ S
    · obtain ⟨w, hwu, hwF, hwι⟩ := hFu u hu
      have hb := card_pt_blk Fq hq hadjL hE hLU π hφ hc0 hm hζ hblk hL.2.2 hLπ hcard hmn' hQ hζn hπg Fr hFr ιS u
        ((hS u).1 hu).2 w (Fu u) hwu hwF hwι
      exact @Finite.of_equiv _ _ hb.1 (Equiv.subtypeEquivRight fun v => and_assoc)
    · haveI : IsEmpty {v : rfixE Fq hadjL →+* Ω // v.comp (algebraMap (Rfin Fq K) (rfixE Fq hadjL)) = u ∧
          (Fr.comp v = v ∧ ∀ c, v (kappaE Fq hadjL c) = (ιS.comp (toStar Fq hq hEU hcard hmn')) c)} :=
        ⟨fun v => hu (v.2.1 ▸ hs v.1 v.2.2)⟩
      infer_instance
  haveI := hfib
  refine (card_eq_sum_fiber (fun v : rfixE Fq hadjL →+* Ω => v.comp (algebraMap (Rfin Fq K) (rfixE Fq hadjL)))
    (fun v => Fr.comp v = v ∧ ∀ c, v (kappaE Fq hadjL c) = (ιS.comp (toStar Fq hq hEU hcard hmn')) c) S hs).trans
    (Finset.sum_congr rfl fun u hu => ?_)
  obtain ⟨w, hwu, hwF, hwι⟩ := hFu u hu
  have hb := card_pt_blk Fq hq hadjL hE hLU π hφ hc0 hm hζ hblk hL.2.2 hLπ hcard hmn' hQ hζn hπg Fr hFr ιS u
    ((hS u).1 hu).2 w (Fu u) hwu hwF hwι
  exact (Nat.card_congr (Equiv.subtypeEquivRight fun v => and_assoc.symm)).trans hb.2

end Main

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_PerfectCx =====
section

/-!
# S4-PD umbrella: the perfect complex and the cone in the S3 chart

Items (1)-(3) are `Def_RP_Tsen`, `Def_RP_TameInertia`, `Def_RP_CdOne`; item (5) (the perfect `Λ[Γ]`-complex, mod `l^m`)
is `Def_RP_PerfectCx_RedPC` and its imports. This file closes item (4) in the S3 chart (`U = Spec Rfin`, boundary over `∞`):
* `h2Equiv_S3`: for `ρ = τ ∘ π` (`π` cut out by a finite unramified `M`), the cone's `H²` is `H²_c = V_Γ`, and the
  cone Frobenius of `φ⁻¹` (`φ` a Frobenius lift, true boundary permutation) is `q • ρ(φ⁻¹)` (`= V_Γ(-1)`).
* **`h2Equiv_lisse`**: the same for every lisse `ρ` (finite `V`, open kernel).
* `cone_h3_eq_zero`: the cone's `H³ = Π_s H²(Γ ⊓ I_s, -)` vanishes.
Explicit hypotheses: `PicDivU` (`cd_l ≤ 1`) and `PicDivX` (residue surjectivity), as in `CdOne` / `Cone_Exist`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000

namespace RamanujanPetersson
namespace PerfectCx

noncomputable section

open CurveCoh Kummer CP4a Residue
open scoped Pointwise Polynomial

attribute [local instance] GalCover.grp GalCover.fG

section Gen

end Gen

section S3

variable {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable {p e : ℕ} [Fact p.Prime] [CharP F p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)

include hq he in
set_option maxHeartbeats 1600000 in
/-- **The cone's `H²` is `H²_c = V_Γ`, with Frobenius `q • ρ(φ⁻¹)`** (S3 chart, `ρ = τ ∘ π`). -/
theorem h2Equiv_S3 {l : ℕ} [Fact l.Prime] (hl : (l : F) ≠ 0) (n : ℕ)
    (hPicU : CdOne.PicDivU (Places.Rfin Fq F) F p l)
    (hPic : PicDivX (Places.Rfin Fq F) F (Places.Rinf Fq F) p (l ^ n))
    {M : IntermediateField F (AlgebraicClosure F)} (hM : M ∈ unramSet (Places.Rfin Fq F) F)
    (hMU : M ≤ maxUnram (Places.Rfin Fq F) F)
    {Gf : Type} [Group Gf] [Fintype Gf] (π : Pi1 (Places.Rfin Fq F) F →* Gf)
    (hπM : ∀ σ, π σ = 1 ↔ σ ∈ (IntermediateField.restrict hMU).fixingSubgroup)
    (hπ : IsOpen (π.ker : Set (Pi1 (Places.Rfin Fq F) F)))
    {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    (D : BdryData (Places.Rfin Fq F) F (Fintype.card Fq) (Places.Rinf Fq F) S)
    (hDB : ∀ Q, D.B Q ↔ IsBdryPrime (Places.Rfin Fq F) F (Places.Rinf Fq F) Q)
    {Λ : Type} [CommRing Λ] [Finite Λ] (hΛ : ((l ^ n : ℕ) : Λ) = 0)
    {V : Type} [AddCommGroup V] [Module Λ V] [Finite V] (τ : Representation Λ Gf V) :
    ∃ E : H2K (τ.comp π) (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) D.inertia (isOpen_comp_ker π τ hπ) ≃ₗ[Λ]
        H2c (τ.comp π) (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)),
      ∀ φ : Pi1 (Places.Rfin Fq F) F, IsFrobLift (Places.Rfin Fq F) F (Fintype.card Fq) φ → ∀ x,
        E (frobH2K (τ.comp π) (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) D.inertia φ⁻¹ (trueTau D φ⁻¹)
            (trueH D φ⁻¹) (isOpen_comp_ker π τ hπ) (trueCompat D φ⁻¹) x) =
          frobH2c (τ.comp π) (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) φ⁻¹ (Fintype.card Fq : Λ) (E x) := by
  letI : Fintype ((pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)).map π) := Fintype.ofFinite _
  letI : ∀ s, Fintype ((pi1geo (Places.Rfin Fq F) F (Fintype.card Fq) ⊓ D.inertia s).map π) :=
    fun _ => Fintype.ofFinite _
  letI : Fintype (CosT π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) D.inertia) := Fintype.ofFinite _
  letI : DecidableEq (CosT π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) D.inertia) := Classical.decEq _
  have hP : ∀ s, IsBdryPrime (Places.Rfin Fq F) F (Places.Rinf Fq F) (D.P s) := fun s => (hDB _).1 (D.mem s)
  have hcov : ∀ Q, IsBdryPrime (Places.Rfin Fq F) F (Places.Rinf Fq F) Q →
      ∃ s, ∃ g ∈ pi1geo (Places.Rfin Fq F) F (Fintype.card Fq), Q = g • D.P s :=
    fun Q hQ => D.cover Q ((hDB Q).2 hQ)
  have hdis : ∀ s s', ∀ g ∈ pi1geo (Places.Rfin Fq F) F (Fintype.card Fq), D.P s' = g • D.P s → s = s' :=
    D.disj
  have hNF : ((l ^ n : ℕ) : F) ≠ 0 := by
    rw [Nat.cast_pow]
    exact pow_ne_zero _ hl
  haveI : NeZero (l ^ n) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  obtain ⟨D', hTWD⟩ := exists_resDat_tw hq he hNF hPic hM hMU π hπM D.P hP hcov hdis D.inertia (fun _ => rfl)
  have hall := CdOne.h2All_geo (Places.Rfin Fq F) Fq he hq (Kummer.perfect_Rfin Fq F) l
    (CP4a.isUnit_cast_Rfin hl) hPicU Λ n
  have hallI : ∀ s, H2All Λ (Pi1 (Places.Rfin Fq F) F)
      (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq) ⊓ D.inertia s) l n :=
    fun s => cone_h3_eq_zero hq he hl hPicU D s Λ n
  have hMo : ∀ m : MonoidAlgebra Λ Gf, (l ^ n) • m = 0 := fun m => by
    rw [← Nat.cast_smul_eq_nsmul Λ, hΛ, zero_smul]
  refine ⟨(D'.toResHyp hΛ hπ).h2Equiv hπ τ hΛ hall hallI, fun φ hφ x => ?_⟩
  have hu := fun s => trueTau_smul D φ⁻¹ s
  refine (D'.toResHyp hΛ hπ).h2Equiv_frob hπ τ hΛ hall hallI φ⁻¹ (trueTau D φ⁻¹) (trueH D φ⁻¹)
    (trueCompat D φ⁻¹) (Fintype.card Fq : Λ) ?_ ?_ ?_ x
  · intro s d
    exact map_inf_conj_iff (I1 := D.inertia (trueTau D φ⁻¹ s)) (I2 := D.inertia s) π _ _
      (fun y => inert_conj_iff (hu s) y) d
  · exact tt_bijective D.P _ hdis φ⁻¹ (trueTau D φ⁻¹) (trueH D φ⁻¹) (trueTau_spec D φ⁻¹)
  · intro s e
    have hg : IsFrobLift (Places.Rfin Fq F) F (Fintype.card Fq)
        (φ⁻¹ * (trueH D φ⁻¹ s : Pi1 (Places.Rfin Fq F) F))⁻¹ := by
      rw [mul_inv_rev, inv_inv]
      exact isFrobLift_geo_mul (inv_mem (trueH D φ⁻¹ s).2) hφ
    have hc : (φ⁻¹ * (trueH D φ⁻¹ s : Pi1 (Places.Rfin Fq F) F))⁻¹ * D'.σ s *
        (φ⁻¹ * (trueH D φ⁻¹ s : Pi1 (Places.Rfin Fq F) F)) ∈ D'.J (trueTau D φ⁻¹ s) :=
      (D'.hJ _ _).2 ⟨bdry_mem _ D.inertia φ⁻¹ (trueTau D φ⁻¹) (trueH D φ⁻¹) (trueCompat D φ⁻¹) s _ (D'.hσ s),
        by rw [map_mul, map_mul, D'.hσπ s, mul_one, map_inv, inv_mul_cancel]⟩
    have h1 := hTWD s (trueTau D φ⁻¹ s) (φ⁻¹ * (trueH D φ⁻¹ s : Pi1 (Places.Rfin Fq F) F)) hg (hu s)
      (MonoidAlgebra Λ Gf) hMo (resK π _ (D'.J (trueTau D φ⁻¹ s)) (D'.hJ (trueTau D φ⁻¹ s)) e)
      (resK_lc π _ _ _ e) (resK_add π _ _ _ e) hc
    exact h1.trans (Nat.cast_smul_eq_nsmul Λ _ _).symm

end S3

end

end PerfectCx
end RamanujanPetersson


end


