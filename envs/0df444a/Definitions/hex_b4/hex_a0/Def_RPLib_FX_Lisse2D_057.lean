-- Prove2me | Definitions.hex_b4.hex_a0.Def_RPLib_FX_Lisse2D_057
-- name    : RPLib_FX_Lisse2D_057
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T10:16:36.065826+00:00
-- url     : https://prove2.me/theorems/b4a09457-defe-5a06-8e2b-d282edfc76ec
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 057
-- statement:
--   File 057 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_RelDat`: S4-EtCompact, O9c assembly A2: the relative class `Φ₀ s` of a pulled-back injective presentation
--   * `S4.Def_RP_EtCompact_RelAdd`: S4-EtCompact, O9c assembly A3: `Φ₀` is additive in `s` and kills `t ≫ π`
--   * `S4.Def_RP_EtLin_RelA`: S4-EtLin, RelA: `Φ₀ (r • s) = r • Φ₀ s` (the relative class is `Λ`-linear in the extension)
--   * `S4.Def_RP_EtCompact_RelWb`: S4-EtCompact, O9c assembly A6b (RelWb): the boundary lifts of `bdδ (mk₀ q)`
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_a0.hex_28.Def_RPLib_FX_Lisse2D_040

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 057

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_RelDat`: S4-EtCompact, O9c assembly A2: the relative class `Φ₀ s` of a pulled-back injective presentation
* `S4.Def_RP_EtCompact_RelAdd`: S4-EtCompact, O9c assembly A3: `Φ₀` is additive in `s` and kills `t ≫ π`
* `S4.Def_RP_EtLin_RelA`: S4-EtLin, RelA: `Φ₀ (r • s) = r • Φ₀ s` (the relative class is `Λ`-linear in the extension)
* `S4.Def_RP_EtCompact_RelWb`: S4-EtCompact, O9c assembly A6b (RelWb): the boundary lifts of `bdδ (mk₀ q)`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_RelDat =====
section

/-!
# S4-EtCompact, O9c assembly A2: the relative class `Φ₀ s` of a pulled-back injective presentation

`j : Spec A ⟶ P¹` open, `G` lisse on `Spec A`, `X₁ := j_! j^* j_* G` (the first term of the boundary sequence),
`s : Λ_{P¹} ⟶ I/X₁` (`I` the injective hull `Injective.under X₁`), `E_s := pbSES s`:

* `isIso_res_cnt`, `aIso : j^* X₁ ≅ G`; `SU`, `hSU` (`0 → G → j^* E_s → Λ_U → 0`), `hP` (lisse), `hR`;
* `lift` (`w`, a lift of `1` at `η̄`), `eps` (a lift of `1` at a boundary point `b`), `vS` (`ψ⁻¹ 1 = v • γ`),
  `wb` (`w'_b := v • sp_b (unit_b ε_b)`), `gs_wb`, `wb_fix` (fixed by the inertia `I_b`);
* **`relD s ∈ H¹_c`**, the class of the relative data, and **`relD_eq`** (any lift `w` computes it).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.RelDat

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.GenTr RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.SpPr
  RamanujanPetersson.EtCompact.BdSeq

section Gen

end Gen

section P1

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j]

variable {G : EtSh Λ (Spec (CommRingCat.of A))} (s : unitSh Λ (P1 k) ⟶ cokernel (Injective.ι (bdSC j G).X₁))

omit [IsAlgClosed k] [IsDomain A] in
theorem eps_spec (b : P1 k) : (((geomPtAt b).stalkF Λ).map (pbSES s).g).hom (eps j s b) = oneStalk Λ b :=
  Classical.choose_spec (exists_eps j s b)

end P1

end RamanujanPetersson.EtCompact.RelDat

end

end

-- ===== S4.Def_RP_EtCompact_RelAdd =====
section

/-!
# S4-EtCompact, O9c assembly A3: `Φ₀` is additive in `s` and kills `t ≫ π`

Everything is read off the images in the injective hull `I` (`φ_s := (j^* fst)_η̄`, `ι : G_η̄ → (j^* I)_η̄`, the
Galois operators `Top τ` on `(j^* I)_η̄`), then `RelAlg.relPair_eq_of`:

* generic: `stalk_lift`, `stalk_g_injective` (stalks of a short exact sequence);
* `iota`, `iota_injective`, `phi`, `phi_i`, `phi_f`, `Top`, `phi_fib`, `gam` (`ψ⁻¹ 1`), `lift_g`, `pi_phi`,
  **`exists_lift_of`** (a lift of `1` with prescribed image in `(j^* I)_η̄`), `pib_injective`, `pi_fst_apply`,
  `phi_wb`;
* **`relD_add`**: `Φ₀ (s₁ + s₂) = Φ₀ s₁ + Φ₀ s₂`; **`relD_comp_pi`**: `Φ₀ (t ≫ π) = 0`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.RelDat

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.GenTr RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.SpPr
  RamanujanPetersson.EtCompact.BdSeq

section Gen

end Gen

section P1

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] {G : EtSh Λ (Spec (CommRingCat.of A))}

section Add

variable (s₁ s₂ : unitSh Λ (P1 k) ⟶ cokernel (Injective.ι (bdSC j G).X₁)) (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] [IsIntegrallyClosed A]

omit [IsAlgClosed k] [IsIntegrallyClosed A] in
theorem fst_eps_add (b : P1 k) (hb : b ∉ Set.range j) :
    (((geomPtAt b).stalkF Λ).map (pullback.fst (cokernel.π (Injective.ι (bdSC j G).X₁)) (s₁ + s₂))).hom
      (eps j (s₁ + s₂) b) =
    (((geomPtAt b).stalkF Λ).map (pullback.fst (cokernel.π (Injective.ι (bdSC j G).X₁)) s₁)).hom (eps j s₁ b) +
    (((geomPtAt b).stalkF Λ).map (pullback.fst (cokernel.π (Injective.ι (bdSC j G).X₁)) s₂)).hom (eps j s₂ b) := by
  apply pib_injective j ⟨b, hb⟩
  rw [map_add, pi_fst_apply, pi_fst_apply, pi_fst_apply, eps_spec, eps_spec, eps_spec, Functor.map_add,
    ModuleCat.hom_add, LinearMap.add_apply]

end Add

end P1

end RamanujanPetersson.EtCompact.RelDat

end

end

-- ===== S4.Def_RP_EtLin_RelA =====
section

/-!
# S4-EtLin, RelA: `Φ₀ (r • s) = r • Φ₀ s` (the relative class is `Λ`-linear in the extension)

* generic (`RelAlg`): `relPair_smul`, `relClass_smul` (scaled lifts in a common injective hull);
* `gs_smul_apply`, `fst_eps_smul`, **`relD_smul`**: `relD j (r • s) = r • relD j s` (same argument as
  S4-EtCompact's `relD_add`, through `exists_lift_of` and `RelAlg.relPair_eq_of`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtCompact.RelAlg

open RamanujanPetersson.EtCompact

end RamanujanPetersson.EtCompact.RelAlg

namespace RamanujanPetersson.EtCompact.RelDat

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.GenTr RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.SpPr
  RamanujanPetersson.EtCompact.BdSeq

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] {G : EtSh Λ (Spec (CommRingCat.of A))}

variable (s : unitSh Λ (P1 k) ⟶ cokernel (Injective.ι (bdSC j G).X₁))

omit [IsAlgClosed k] [IsDomain A] in
theorem fst_eps_smul (r : Λ) (b : P1 k) (hb : b ∉ Set.range j) :
    (((geomPtAt b).stalkF Λ).map (pullback.fst (cokernel.π (Injective.ι (bdSC j G).X₁)) (r • s))).hom
      (eps j (r • s) b) =
    r • (((geomPtAt b).stalkF Λ).map (pullback.fst (cokernel.π (Injective.ι (bdSC j G).X₁)) s)).hom (eps j s b) := by
  apply pib_injective j ⟨b, hb⟩
  rw [map_smul, pi_fst_apply, pi_fst_apply, eps_spec, eps_spec, Functor.map_smul, ModuleCat.hom_smul,
    LinearMap.smul_apply]

end RamanujanPetersson.EtCompact.RelDat

end

end

-- ===== S4.Def_RP_EtCompact_RelWb =====
section

/-!
# S4-EtCompact, O9c assembly A6b (RelWb): the boundary lifts of `bdδ (mk₀ q)`

* `yb`, `fst_eps_bd`; **`phi_wb_bd`**: `φ (w'_b) = ι (v • sp_b (y_b))`.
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

omit [IsAlgClosed k] [IsDomain A] in
theorem fst_eps_bd (q : unitSh Λ (P1 k) ⟶ bdQ j G) (b : Bd j) :
    (((geomPtAt b.1).stalkF Λ).map (pullback.fst (cokernel.π (Injective.ι (bdSC j G).X₁)) (q ≫ rbar j G))).hom
      (eps j (q ≫ rbar j G) b.1) = (((geomPtAt b.1).stalkF Λ).map (rr j G)).hom (yb j q b) := by
  apply pib_injective j b
  rw [pi_fst_apply, eps_spec]
  have e1 := congrArg (fun φ => ModuleCat.Hom.hom (((geomPtAt b.1).stalkF Λ).map φ) (yb j q b)) (rbar_spec j G)
  simp only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at e1
  rw [← e1, g_bdStk_apply, Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]

end RamanujanPetersson.EtCompact.RelDat

end

end


