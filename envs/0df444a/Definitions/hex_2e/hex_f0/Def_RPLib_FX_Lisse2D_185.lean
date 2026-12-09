-- Prove2me | Definitions.hex_2e.hex_f0.Def_RPLib_FX_Lisse2D_185
-- name    : RPLib_FX_Lisse2D_185
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T15:24:02.321637+00:00
-- url     : https://prove2.me/theorems/2ef03747-4908-5af4-a6f4-d64d387bfb86
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 185
-- statement:
--   File 185 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_Lefschetz_CoverLef`: S4-Lefschetz, L4 assembly: the Lefschetz formula of a cover `E ⊆ K_U`, read inside `π₁(U)`
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_ff.hex_6e.Def_RPLib_FX_Lisse2D_160

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 185

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_Lefschetz_CoverLef`: S4-Lefschetz, L4 assembly: the Lefschetz formula of a cover `E ⊆ K_U`, read inside `π₁(U)`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_Lefschetz_CoverLef =====
section

/-!
# S4-Lefschetz, L4 assembly: the Lefschetz formula of a cover `E ⊆ K_U`, read inside `π₁(U)`

For a finite separable `E/K` inside `K_U` with full constant field `k' = Kc Fq E`, an ambient `G' = H·Γ`
(`H = range thetaE`) and a Frobenius lift `φ` of `E` over `k'`:
`Tr(F^m | H²_c(Γ ∩ G'; Ind_H^{G'} Λ)) - Tr(F^m | H¹_c(Γ ∩ G'; Ind_H^{G'} Λ)) = #(Spec R_E)(𝔽_{q'^m})`,
with `F` the Frobenius at `thetaE φ⁻¹` (true boundary data of `U`) and `χ = #k'` on `H²_c`.

* `hlq_Kc`: `l ∤ q ⇒ l ∤ #k'`; `exists_cosetReps_E`; `trH2Sub` (the `H²_c` trace on the `G'` side);
* **`lefschetz_cover`** (CP4 on `E` + `trace_cover_sub` + `trace_frobH2c_ind`), stated with `trH2Sub` /
  `trH1Sub` (the olean export step folds over every public theorem type: keep them small).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial
open scoped Pointwise

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open Places GalCover CurveCoh CP4a CupDuality Representation

section CoverLef

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E] [Algebra.IsSeparable K E]
  (hE : E ≤ maxUnram Fq[X] K)

variable {p e : ℕ} [Fact p.Prime] [CharP K p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)

include hq he in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 400000 in
/-- **L4 (cover Lefschetz inside `π₁(U)`)**: for `G' = H·Γ`, a Frobenius lift `φ` of `E` over `k'` and `m ≥ 1`,
`Tr(F^m | H²_c(Γ ∩ G'; Ind Λ)) - Tr(F^m | H¹_c(Γ ∩ G'; Ind Λ)) = #(R_E →ₐ[k'] L)` with `[L : k'] = m`. -/
theorem lefschetz_cover (l n : ℕ) [Fact l.Prime] (hn : 0 < n) {N : ℕ} [NeZero N] (hN : N = l ^ n)
    (hlq : ¬ l ∣ Fintype.card Fq) {G' : Subgroup (Pi1 (Rfin Fq K) K)}
    (hΓ : pi1geo (Rfin Fq K) K (Fintype.card Fq) ≤ G') (hH : (thetaE Fq K E hE).range ≤ G')
    (hcov' : ∀ x ∈ G', ∃ a ∈ (thetaE Fq K E hE).range, ∃ b ∈ pi1geo (Rfin Fq K) K (Fintype.card Fq), x = a * b)
    (φ : Pi1 (Rfin (Kc Fq E) E) E) (hφ : IsFrobLift (Rfin (Kc Fq E) E) E (Fintype.card (Kc Fq E)) φ)
    (m : ℕ) (hm : 1 ≤ m) (L : Type) [Field L] [Algebra (Kc Fq E) L] [Finite L]
    (hL : Module.finrank (Kc Fq E) L = m) :
    trH2Sub Fq K E hE N hH φ⁻¹ (Fintype.card (Kc Fq E) : ZMod N) m - trH1Sub Fq K E hE N hΓ hH φ⁻¹ m =
      (Nat.card (Rfin (Kc Fq E) E →ₐ[Kc Fq E] L) : ZMod N) := by
  -- every `obtain` destructs a local hypothesis: `obtain .. := <term>` generalizes the term in this large goal,
  -- and `kabstract` (no sharing cache) ran > 25 min in v1; no `rw` on the goal for the same reason.
  have hR := exists_cosetReps_E Fq K E hE
  obtain ⟨R⟩ := hR
  have : CharP E p := charP_of_injective_algebraMap (algebraMap K E).injective p
  have hc := card_Kc Fq E p
  obtain ⟨e', he', hqE⟩ := hc
  have := finite_bdryS (Fq := Kc Fq E) (F := E) hqE he'
  let := Fintype.ofFinite (BdryS (Rfin (Kc Fq E) E) E (Fintype.card (Kc Fq E)) (Rinf (Kc Fq E) E))
  let : DecidableEq (BdryS (Rfin (Kc Fq E) E) E (Fintype.card (Kc Fq E)) (Rinf (Kc Fq E) E)) :=
    Classical.decEq _
  have hcp := CP4.lefschetz_point_count (Fq := Kc Fq E) (F := E) (constField_eq_bot Fq E) hqE he' l n hn hN
    (hlq_Kc Fq K E l hlq) φ hφ m hm L hL
  have h2 : LinearMap.trace (ZMod N) (curveH2c (Fintype.card (Kc Fq E))
        (Representation.trivial (ZMod N) (Pi1 (Rfin (Kc Fq E) E) E) (ZMod N)))
        (geomFrobH2c (Fintype.card (Kc Fq E))
          (Representation.trivial (ZMod N) (Pi1 (Rfin (Kc Fq E) E) E) (ZMod N)) φ ^ m) =
        (Fintype.card (Kc Fq E) : ZMod N) ^ m :=
    CP4a.trace_frobH2c_triv _ _ _ m
  have h1 : trH2Sub Fq K E hE N hH φ⁻¹ (Fintype.card (Kc Fq E) : ZMod N) m =
      (Fintype.card (Kc Fq E) : ZMod N) ^ m :=
    trace_frobH2c_ind ((Representation.trivial (ZMod N) (thetaE Fq K E hE).range (ZMod N)).comp
      (downH (thetaE Fq K E hE).range G')) (fun _ => rfl) (cosetReps_sub hΓ R) (hcov_sub hΓ hH hcov')
      ((upH hH (rangeElt (thetaE Fq K E hE) φ⁻¹) : (thetaE Fq K E hE).range.subgroupOf G') : G')
      (Fintype.card (Kc Fq E) : ZMod N) m
  have h3 := trace_cover_sub Fq K E hE hq he N hΓ hH hcov' R φ⁻¹ m
  exact (congrArg₂ HSub.hSub (h1.trans h2.symm) h3).trans hcp

end CoverLef

end

end Lefschetz
end RamanujanPetersson


end


