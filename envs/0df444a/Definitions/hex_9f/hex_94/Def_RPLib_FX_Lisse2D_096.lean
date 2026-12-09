-- Prove2me | Definitions.hex_9f.hex_94.Def_RPLib_FX_Lisse2D_096
-- name    : RPLib_FX_Lisse2D_096
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T11:08:40.242519+00:00
-- url     : https://prove2.me/theorems/9f945240-ea92-5271-a847-66e35042880c
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 096
-- statement:
--   File 096 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_GOS_B_GCnt`: S4-GOS-B, part GCnt: subgroup sums of the point counts on the concrete cover (O6c)
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_b3.hex_78.Def_RPLib_FX_Lisse2D_089

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 096

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_GOS_B_GCnt`: S4-GOS-B, part GCnt: subgroup sums of the point counts on the concrete cover (O6c)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_GOS_B_GCnt =====
section

/-!
# S4-GOS-B, part GCnt: subgroup sums of the point counts on the concrete cover (O6c)

`K = RatFunc 𝔽_q`, `M ⊆ K_U` finite Galois and unramified over `R_fin(K)`, `π : π_1 → Gf` with kernel `π_1(M)` and
`π` surjective, `ι = iotaG : Gal(M/K) ≅ Gf`. For `H ≤ Gal(M/K)`, `E' = M^H`, `m > 0`:
**`sum_ptSeq_map`**: `Σ_{h ∈ ι H} ptSeq h m = |ι H| · weilSeq E' m` (`= |H| · #Hom_{𝔽_q}(R_fin(E'), 𝔽_{q^m})`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial IsDedekindDomain

namespace RamanujanPetersson.GOS

noncomputable section

open Places GalCover CurveCoh Lefschetz CupDuality CP4a

section GCnt

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {p e : ℕ} [Fact p.Prime] [CharP (RatFunc Fq) p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)

variable {M : IntermediateField (RatFunc Fq) (AlgebraicClosure (RatFunc Fq))} [FiniteDimensional (RatFunc Fq) M]
  [IsGalois (RatFunc Fq) M] (hun : IsUnramifiedSub (Rfin Fq (RatFunc Fq)) (RatFunc Fq) M)
  (hMU : M ≤ maxUnram (Rfin Fq (RatFunc Fq)) (RatFunc Fq))
  {Gf : Type} [Group Gf] [Fintype Gf] (π : Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq) →* Gf)
  (hπM : ∀ σ, π σ = 1 ↔ σ ∈ (IntermediateField.restrict hMU).fixingSubgroup) (hπs : Function.Surjective π)

variable {φ : Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq)}
  (hφ : IsFrobLift (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq) φ)

include hun hπs in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 3200000 in
/-- **O6c: subgroup sums of the point counts** = `|H| ·` the affine point counts of `M^H`. -/
theorem sum_ptSeq_map (H : Subgroup (M ≃ₐ[RatFunc Fq] M)) [Fintype (H.map (iotaG Fq hMU π hπM))] {m : ℕ}
    (hm : 0 < m) :
    ∑ h : H.map (iotaG Fq hMU π hπM), ptSeq Fq (RatFunc Fq) hq he hφ π (h : Gf) m =
      (Nat.card (H.map (iotaG Fq hMU π hπM)) : ℤ) * weilSeq Fq (fixF Fq M (M ≃ₐ[RatFunc Fq] M) H) m := by
  have hspec := (exists_ptData_alg Fq (RatFunc Fq) hq he hφ hm
    (Nat.mul_pos hm (Fintype.card_pos (α := Gf)))).choose_spec.choose_spec
  have hQm : 1 < Fintype.card Fq ^ m := Nat.one_lt_pow hm.ne' Fintype.one_lt_card
  have hfr := frob_alg Fq (RatFunc Fq) hq m
  let P : (Rfin Fq (fixF Fq M (M ≃ₐ[RatFunc Fq] M) H) →+* AlgebraicClosure (RatFunc Fq)) → Prop := fun v =>
    v.comp (algebraMap Fq _) = algebraMap Fq (AlgebraicClosure (RatFunc Fq)) ∧
      ∀ r, v r ^ (Fintype.card Fq ^ m) = v r
  let res : (Rfin Fq (fixF Fq M (M ≃ₐ[RatFunc Fq] M) H) →+* AlgebraicClosure (RatFunc Fq)) →
      (Rfin Fq (RatFunc Fq) →+* AlgebraicClosure (RatFunc Fq)) := fun v => v.comp (algebraMap _ _)
  have hcomp : ∀ v : Rfin Fq (fixF Fq M (M ≃ₐ[RatFunc Fq] M) H) →+* AlgebraicClosure (RatFunc Fq),
      (res v).comp (algebraMap Fq (Rfin Fq (RatFunc Fq))) = v.comp (algebraMap Fq _) := fun v => by
    rw [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq]
  have hs : ∀ v, P v → res v ∈ ptSet Fq (RatFunc Fq) hq he hφ Gf hm := fun v hv =>
    (hspec.1 _).2 ⟨by rw [hcomp, hv.1, ιK_comp_algebraMap],
      RingHom.ext fun a => (hfr _).trans (hv.2 _)⟩
  haveI : ∀ u, Finite {v // res v = u ∧ P v} := fun u =>
    ((finite_ptSet Fq (fixF Fq M (M ≃ₐ[RatFunc Fq] M) H) hm _ hfr
      (algebraMap Fq (AlgebraicClosure (RatFunc Fq)))).subset
      (t := {v | res v = u ∧ P v}) fun v hv => ⟨hv.2.1, RingHom.ext fun r => (hfr _).trans (hv.2.2 r)⟩).to_subtype
  have hu_card : ∀ u ∈ ptSet Fq (RatFunc Fq) hq he hφ Gf hm,
      Nat.card {b : Gf // b⁻¹ * π (ptFu Fq (RatFunc Fq) hq he hφ Gf hm u) * b ∈ H.map (iotaG Fq hMU π hπM)} =
        Nat.card H * Nat.card {v // res v = u ∧ P v} := by
    intro u hu
    obtain ⟨w, hwu, hwF, -⟩ := hspec.2 u hu
    have hmem := (hspec.1 u).1 hu
    have hfinu : (Set.range u).Finite := (finite_setOf_pow_eq hQm).subset (by
      rintro _ ⟨a, rfl⟩
      show u a ^ (Fintype.card Fq ^ m) = u a
      rw [← hfr]
      exact RingHom.congr_fun hmem.2 a)
    rw [card_conj_map_iotaG Fq hMU π hπM hπs, card_conj_mem_eq Fq hun hMU H _ u hfinu w hwu
      (ptFu Fq (RatFunc Fq) hq he hφ Gf hm u) hwF, mul_comm]
    congr 1
    refine Nat.card_congr (Equiv.subtypeEquivRight fun v => ⟨fun h => ⟨h.1, ?_, ?_⟩, fun h => ⟨h.1, ?_⟩⟩)
    · rw [← hcomp, show res v = u from h.1, hmem.1, ιK_comp_algebraMap]
    · exact fun r => (hfr _).symm.trans (RingHom.congr_fun h.2 r)
    · exact RingHom.ext fun r => (hfr _).trans (h.2.2 r)
  have hmain : (∑ u ∈ ptSet Fq (RatFunc Fq) hq he hφ Gf hm,
      Nat.card {b : Gf // b⁻¹ * π (ptFu Fq (RatFunc Fq) hq he hφ Gf hm u) * b ∈ H.map (iotaG Fq hMU π hπM)}) =
        Nat.card H * Nat.card {v // P v} := by
    rw [card_eq_sum_fiber res P _ hs, Finset.mul_sum]
    exact Finset.sum_congr rfl hu_card
  haveI := finite_levelField_alg (Fq := Fq) (Ω := AlgebraicClosure (RatFunc Fq)) hm
  rw [sum_ptSeq_subgroup Fq (RatFunc Fq) hq he hφ π hm, hmain,
    weilSeq_pos Fq (fixF Fq M (M ≃ₐ[RatFunc Fq] M) H) hm (levelField Fq (AlgebraicClosure (RatFunc Fq)) m)
      (finrank_levelField_alg hm),
    ← card_fixed_eq_card_algHom,
    Nat.card_congr (H.equivMapOfInjective _ (iotaG_injective Fq hMU π hπM)).toEquiv.symm]
  push_cast
  rfl

end GCnt

end

end RamanujanPetersson.GOS


end


