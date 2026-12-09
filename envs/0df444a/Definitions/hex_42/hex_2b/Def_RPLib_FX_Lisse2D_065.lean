-- Prove2me | Definitions.hex_42.hex_2b.Def_RPLib_FX_Lisse2D_065
-- name    : RPLib_FX_Lisse2D_065
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T10:21:38.547915+00:00
-- url     : https://prove2.me/theorems/422b0503-ef0c-530f-a3a4-c782aa45db7d
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 065
-- statement:
--   File 065 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_PtSec`: S4-EtCompact, E7 (O9c-2): global sections of sheaves supported on finitely many closed points
--   * `S4.Def_RP_EtCompact_RelDat`: S4-EtCompact, O9c assembly A2: the relative class `Φ₀ s` of a pulled-back injective presentation
--   * `S4.Def_RP_EtCompact_RelWb`: S4-EtCompact, O9c assembly A6b (RelWb): the boundary lifts of `bdδ (mk₀ q)`
--   * `S4.Def_RP_Lefschetz_PtCov`: S4-Lefschetz, L5c3: one finite level for all blocks, normalized Frobenius elements at points
--   * `S4.Def_RP_Lefschetz_PtData`: S4-Lefschetz, L6b: the point data of the trace formula
--   * `S4.Def_RP_GOS_B_Cnt`: S4-GOS-B, part Cnt: the twisted Frobenius traces of the perfect complex are `l`-independent point counts
--   * `S4.Def_RP_GOS_B_Sub`: S4-GOS-B, part Sub: subgroup sums of the point counts (O6b, group theory)
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_3b.hex_1e.Def_RPLib_FX_Lisse2D_046
import Definitions.hex_17.hex_d6.Def_RPLib_FX_Lisse2D_047
import Definitions.hex_6f.hex_4f.Def_RPLib_FX_Lisse2D_049
import Definitions.hex_a2.hex_42.Def_RPLib_FX_Lisse2D_056
import Definitions.hex_b4.hex_a0.Def_RPLib_FX_Lisse2D_057

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 065

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_PtSec`: S4-EtCompact, E7 (O9c-2): global sections of sheaves supported on finitely many closed points
* `S4.Def_RP_EtCompact_RelDat`: S4-EtCompact, O9c assembly A2: the relative class `Φ₀ s` of a pulled-back injective presentation
* `S4.Def_RP_EtCompact_RelWb`: S4-EtCompact, O9c assembly A6b (RelWb): the boundary lifts of `bdδ (mk₀ q)`
* `S4.Def_RP_Lefschetz_PtCov`: S4-Lefschetz, L5c3: one finite level for all blocks, normalized Frobenius elements at points
* `S4.Def_RP_Lefschetz_PtData`: S4-Lefschetz, L6b: the point data of the trace formula
* `S4.Def_RP_GOS_B_Cnt`: S4-GOS-B, part Cnt: the twisted Frobenius traces of the perfect complex are `l`-independent point counts
* `S4.Def_RP_GOS_B_Sub`: S4-GOS-B, part Sub: subgroup sums of the point counts (O6b, group theory)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_PtSec =====
section

/-!
# S4-EtCompact, E7 (O9c-2): global sections of sheaves supported on finitely many closed points

`Y` locally noetherian and quasi-compact, `S` a finite set of closed points with trivial `Gal`, `Q` with zero stalks
off `S`:
* `h0Pt Q S : H^0(Y, Q) → ∏_{s ∈ S} Q_s̄` (the stalk values `α_s̄(1)`); `h0Pt_injective`;
* `sc_homEquiv`: `c(1)` over the terminal object is the adjunct of `c`; `h0Eval_ofSec`: the map attached to a global
  section `q` has stalk value the germ of `q`;
* **`h0Pt_surjective`** (sections with prescribed germs, `Cech.exists_ux_eq`), **`h0PtEquiv`**;
* on `P¹`: **`P1.h0BdEquiv`**: `H^0(P¹, Q) ≃ ∏_{s ∉ U} Q_s̄` for the boundary sheaf `Q = coker(j_! G → j_* G)` of a
  nonempty open `j : U ⟶ P¹` with finite complement `S`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.PtSec

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact Cech Supp

universe u

end RamanujanPetersson.EtCompact.PtSec

namespace RamanujanPetersson.EtCompact.CurveHn

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact BdSeq PtSec

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ]

variable {U : Scheme.{0}} (j : U ⟶ P1 k) [IsOpenImmersion j]

/-- **`H^0(P¹, Q) ≃ ∏_{s ∉ U} Q_s̄`** for the boundary sheaf of a nonempty open `j : U ⟶ P¹` with finite
complement `S`. -/
def P1.h0BdEquiv (hη : P1.genPt k ∈ Set.range j) (S : Finset (P1 k)) (hS : ∀ y, y ∈ S ↔ y ∉ Set.range j)
    (G : EtSh Λ U) : H Λ (bdQ j G) 0 ≃+ ((s : S) → stalk Λ (bdQ j G) s) :=
  h0PtEquiv (bdQ j G) S
    (fun s hs => P1.isClosed_of_ne_genPt k s fun h => (hS s).1 hs (by rw [h]; exact hη))
    (fun y hy => by
      obtain ⟨t, rfl⟩ := not_not.1 (fun h => hy ((hS y).2 h))
      exact StkTr.isZero_cokernel_counit j _ t)
    (fun y hy => P1.gal_closed k y hy)

end RamanujanPetersson.EtCompact.CurveHn

end

end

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

theorem gs_wb (b : Bd j) :
    gs A ((res j Λ).map (pbSES s).g ≫ (resUnitIsoOf (Λ := Λ) j).hom) (wb j s b) = oneStalk Λ (genPt A) := by
  have himg := FixLift.img_spHom' j b.1 (bd_closed j b) (pbSES s).g (eps j s b.1) (eps_spec j s b.1)
  exact ((congrArg (fun φ => ModuleCat.Hom.hom φ (wb j s b))
      (((geomPtAt (genPt A)).stalkF Λ).map_comp ((res j Λ).map (pbSES s).g) (resUnitIsoOf (Λ := Λ) j).hom)).trans
    (congrArg (((geomPtAt (genPt A)).stalkF Λ).map (resUnitIsoOf (Λ := Λ) j).hom).hom
      ((LinearMap.map_smul _ (vS Λ j) _).trans ((congrArg (vS Λ j • ·) himg).trans (vS_spec j).symm)))).trans
    (psi_inv_one j)

variable (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] [IsIntegrallyClosed A]

omit [IsIntegrallyClosed A] in
theorem wb_p (w : stalk Λ ((res j Λ).obj (pbSES s).X₂) (genPt A))
    (hw : gs A ((res j Λ).map (pbSES s).g ≫ (resUnitIsoOf (Λ := Λ) j).hom) w = oneStalk Λ (genPt A)) (b : Bd j) :
    (unitCoord Λ (genPt A) ∘ₗ gs A (SU j s).g) (wb j s b) = (unitCoord Λ (genPt A) ∘ₗ gs A (SU j s).g) w :=
  congrArg (unitCoord Λ (genPt A)) ((gs_wb j s b).trans hw.symm)

end P1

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

/-- **`φ (w'_b) = ι (v • sp_b y_b)`** for `s = q ≫ rbar`. -/
theorem phi_wb_bd (q : unitSh Λ (P1 k) ⟶ bdQ j G) (b : Bd j) :
    phi j (q ≫ rbar j G) (wb j (q ≫ rbar j G) b) =
      iota j G (vS Λ j • (spHom' j b.1 (bd_closed j b) G).hom (yb j q b)) := by
  have h1 := congrArg (fun φ => ModuleCat.Hom.hom φ (yb j q b))
    (((geomPtAt b.1).stalkF Λ).map_comp (rr j G) ((resAdj j Λ).unit.app (Injective.under (bdSC j G).X₁)))
  have h2 := congrArg (fun φ => ModuleCat.Hom.hom φ (yb j q b))
    (((geomPtAt b.1).stalkF Λ).map_comp ((resAdj j Λ).unit.app ((push j Λ).obj G))
      ((push j Λ).map ((res j Λ).map (rr j G))))
  have h3 := congrArg (fun φ => ModuleCat.Hom.hom (((geomPtAt b.1).stalkF Λ).map φ) (yb j q b))
    ((resAdj j Λ).unit.naturality (rr j G))
  have un : (((geomPtAt b.1).stalkF Λ).map ((push j Λ).map ((res j Λ).map (rr j G)))).hom
      ((((geomPtAt b.1).stalkF Λ).map ((resAdj j Λ).unit.app ((push j Λ).obj G))).hom (yb j q b)) =
      (((geomPtAt b.1).stalkF Λ).map ((resAdj j Λ).unit.app (Injective.under (bdSC j G).X₁))).hom
        ((((geomPtAt b.1).stalkF Λ).map (rr j G)).hom (yb j q b)) :=
    (h2.symm.trans h3.symm).trans h1
  have nat : (spHom' j b.1 (bd_closed j b) ((res j Λ).obj (Injective.under (bdSC j G).X₁))).hom
      ((((geomPtAt b.1).stalkF Λ).map ((push j Λ).map ((res j Λ).map (rr j G)))).hom
        ((((geomPtAt b.1).stalkF Λ).map ((resAdj j Λ).unit.app ((push j Λ).obj G))).hom (yb j q b))) =
      gs A ((res j Λ).map (rr j G)) ((spHom' j b.1 (bd_closed j b) ((res j Λ).obj ((push j Λ).obj G))).hom
        ((((geomPtAt b.1).stalkF Λ).map ((resAdj j Λ).unit.app ((push j Λ).obj G))).hom (yb j q b))) :=
    congrArg (fun φ => ModuleCat.Hom.hom φ
        ((((geomPtAt b.1).stalkF Λ).map ((resAdj j Λ).unit.app ((push j Λ).obj G))).hom (yb j q b)))
      (spHom'_natural j b.1 (bd_closed j b) ((res j Λ).map (rr j G)))
  have h4 : (((geomPtAt b.1).stalkF Λ).map ((push j Λ).map (ParExt.cu j G))).hom
      ((((geomPtAt b.1).stalkF Λ).map ((resAdj j Λ).unit.app ((push j Λ).obj G))).hom (yb j q b)) = yb j q b := by
    have h := congrArg (fun φ => ModuleCat.Hom.hom (((geomPtAt b.1).stalkF Λ).map φ) (yb j q b))
      ((resAdj j Λ).right_triangle_components G)
    simp only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at h
    exact h.trans (congrArg (fun φ => ModuleCat.Hom.hom φ (yb j q b)) (((geomPtAt b.1).stalkF Λ).map_id _))
  have natcu : (spHom' j b.1 (bd_closed j b) G).hom
      ((((geomPtAt b.1).stalkF Λ).map ((push j Λ).map (ParExt.cu j G))).hom
        ((((geomPtAt b.1).stalkF Λ).map ((resAdj j Λ).unit.app ((push j Λ).obj G))).hom (yb j q b))) =
      gs A (ParExt.cu j G) ((spHom' j b.1 (bd_closed j b) ((res j Λ).obj ((push j Λ).obj G))).hom
        ((((geomPtAt b.1).stalkF Λ).map ((resAdj j Λ).unit.app ((push j Λ).obj G))).hom (yb j q b))) :=
    congrArg (fun φ => ModuleCat.Hom.hom φ
        ((((geomPtAt b.1).stalkF Λ).map ((resAdj j Λ).unit.app ((push j Λ).obj G))).hom (yb j q b)))
      (spHom'_natural j b.1 (bd_closed j b) (ParExt.cu j G))
  have hsp : gs A (ParExt.cu j G) ((spHom' j b.1 (bd_closed j b) ((res j Λ).obj ((push j Λ).obj G))).hom
        ((((geomPtAt b.1).stalkF Λ).map ((resAdj j Λ).unit.app ((push j Λ).obj G))).hom (yb j q b))) =
      (spHom' j b.1 (bd_closed j b) G).hom (yb j q b) :=
    natcu.symm.trans (congrArg (spHom' j b.1 (bd_closed j b) G).hom h4)
  refine (phi_wb j _ b).trans ?_
  rw [fst_eps_bd, ← un, nat, ← iota_cu, hsp, LinearMap.map_smul]

end RamanujanPetersson.EtCompact.RelDat

end

end

-- ===== S4.Def_RP_Lefschetz_PtCov =====
section

/-!
# S4-Lefschetz, L5c3: one finite level for all blocks, normalized Frobenius elements at points

* `exists_unramSet_fix`: a finite unramified Galois level `L` containing a finite set of `K_U`, whose fixer in
  `π₁(U)` lies in a given open subgroup; `fix_of_resPt_eq_one`, `pi_eq_of_resPt_eq`, `piBar` (`π` through
  `Gal(L/K)`), `piBar_resPt`.
* `isConj_of_isFrobPt`: two Frobenius elements at the same point are conjugate modulo an open normal subgroup.
* `kStar hq n`: the constants `x ∈ K_U` with `x ^ (q ^ n) = x` (a finite field with an `Fq`-algebra structure),
  `incStar` into the pro-chart.
* `exists_normFrob`: at every point `u` (with `Fr ∘ u = u`, finite image) there are a point `w` of the pro-chart over
  `u` and a Frobenius element `F` (`w ∘ F = Fr ∘ w`) with `w = ιS` on `kStar` (normalization by `φ ^ j`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open GalCover CurveCoh

section PtCovLevel

end PtCovLevel

section KStar

variable (A K : Type) [CommRing A] [Field K] [Algebra A K]
variable {k0 : Type} [Field k0] [Fintype k0] [Algebra k0 K] {p e : ℕ} [Fact p.Prime] [CharP K p]

variable [IsDomain A] [IsFractionRing A K] [IsIntegrallyClosed A] [IsNoetherianRing A]

/-- **Normalized Frobenius elements**: at a point `u` of `A` (fixed by `Fr`, finite image) there are a point `w` of
the pro-chart over `u` with prescribed values `ιS` on the constants `kStar`, and `F ∈ π₁(U)` with `w ∘ F = Fr ∘ w`. -/
theorem exists_normFrob [Algebra k0 A] [IsScalarTower k0 A K] (hq : Fintype.card k0 = p ^ e) (n : ℕ)
    (hQ : 1 < p ^ (e * n)) {φ : Pi1 A K} (hφ : IsFrobLift A K (Fintype.card k0) φ)
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] (Fr : Ω →+* Ω) (ιS : kStar A K hq n →+* Ω) (u : A →+* Ω)
    (hu : ∀ a, Fr (u a) = u a) (hfin : (Set.range u).Finite)
    (hι : ∀ c : k0, ιS (algebraMap k0 _ c) = u (algebraMap k0 A c)) :
    ∃ (w : proChart A K A →+* Ω) (F : Pi1 A K), w.comp (algebraMap A _) = u ∧ (∀ b, w (F • b) = Fr (w b)) ∧
      ∀ x, w (incStar A K hq n hQ x) = ιS x := by
  haveI := faithfulSMul_proChart A K
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => by
    rw [h, mul_zero, pow_zero] at hQ
    exact lt_irrefl 1 hQ
  obtain ⟨w1, hw1⟩ := exists_hom_extend (B := proChart A K A) u
  have hwa : ∀ a, w1 (algebraMap A _ a) = u a := fun a => RingHom.congr_fun hw1 a
  obtain ⟨F1, hF1⟩ := exists_frob_pro A K Fr w1 (fun a => by rw [hwa, hu]) (by rw [hw1]; exact hfin)
  haveI := finite_kStar A K hq n hQ
  obtain ⟨j, hj⟩ := CP4a.exists_frob_pow_of_finite (k0 := k0) (w1.comp (incStar A K hq n hQ)) ιS (fun c => by
    rw [RingHom.comp_apply, incStar_algebraMap, hwa, hι])
  have hconst : ∀ x : kStar A K hq n, IsConst (Fintype.card k0) (x : maxUnram A K) := fun x =>
    ⟨n, hn, (mem_kStar A K hq n x).1 x.2⟩
  refine ⟨w1.comp (MulSemiringAction.toRingHom (Pi1 A K) (proChart A K A) (φ ^ j)), (φ ^ j)⁻¹ * F1 * φ ^ j,
    ?_, ?_, ?_⟩
  · refine RingHom.ext fun a => ?_
    show w1 ((φ ^ j) • algebraMap A (proChart A K A) a) = u a
    rw [smul_algebraMap_proChart, hwa]
  · intro b
    show w1 ((φ ^ j) • (((φ ^ j)⁻¹ * F1 * φ ^ j) • b)) = Fr (w1 ((φ ^ j) • b))
    rw [← mul_smul, mul_assoc, mul_inv_cancel_left, mul_smul, hF1]
  · intro x
    show w1 ((φ ^ j) • incStar A K hq n hQ x) = ιS x
    rw [hj x, RingHom.comp_apply, ← map_pow]
    congr 1
    refine Subtype.ext ?_
    rw [SubmonoidClass.coe_pow]
    exact frob_pow_apply hφ (hconst x) j

end KStar

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_PtData =====
section

/-!
# S4-Lefschetz, L6b: the point data of the trace formula

* `finite_homs_of_adjoin`: ring maps `R → Ω` out of a finitely generated `k`-algebra, with fixed restriction to `k`
  and values in a finite set, form a finite set.
* `finite_ptSet`: the `F_{q^m}`-points of `U` (ring maps `u : R → Ω` with prescribed restriction to `F_q` and
  `Fr ∘ u = u`, `Fr = (·)^(q^m)`) form a finite set.
* **`exists_ptData`**: a finite set `S` of these points together with normalized Frobenius elements `F_u`: exactly the
  hypotheses `hS`, `hFu` of `lefschetz_twist`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open Places GalCover CurveCoh

section PtDataGen

end PtDataGen

section PtData

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]

variable {p e : ℕ} [Fact p.Prime] [CharP K p] (hq : Fintype.card Fq = p ^ e)

include hq in
/-- **L6b: point data.** The finite set `S` of `F_{q^m}`-points of `U` (with restriction `ιS` to `F_q`) and normalized
Frobenius elements `F_u` at them: exactly the hypotheses `hS`, `hFu` of `lefschetz_twist`. -/
theorem exists_ptData {r : ℕ} (hQ : 1 < p ^ (e * r)) {φ : Pi1 (Rfin Fq K) K}
    (hφ : IsFrobLift (Rfin Fq K) K (Fintype.card Fq) φ) {Ω : Type} [Field Ω] [IsAlgClosed Ω] {m : ℕ} (hm : 0 < m)
    (Fr : Ω →+* Ω) (hFr : ∀ z, Fr z = z ^ (Fintype.card Fq ^ m)) (ιS : kStar (Rfin Fq K) K hq r →+* Ω) :
    ∃ (S : Finset (Rfin Fq K →+* Ω)) (Fu : (Rfin Fq K →+* Ω) → Pi1 (Rfin Fq K) K),
      (∀ u, u ∈ S ↔ (u.comp (algebraMap Fq (Rfin Fq K)) = ιS.comp (algebraMap Fq (kStar (Rfin Fq K) K hq r)) ∧
        Fr.comp u = u)) ∧
      ∀ u ∈ S, ∃ w : proChart (Rfin Fq K) K (Rfin Fq K) →+* Ω,
        w.comp (algebraMap (Rfin Fq K) _) = u ∧ (∀ b, w (Fu u • b) = Fr (w b)) ∧
          ∀ x, w (incStar (Rfin Fq K) K hq r hQ x) = ιS x := by
  classical
  have hT := finite_ptSet Fq K hm Fr hFr (ιS.comp (algebraMap Fq (kStar (Rfin Fq K) K hq r)))
  have hQm : 1 < Fintype.card Fq ^ m := Nat.one_lt_pow hm.ne' Fintype.one_lt_card
  have hS : ∀ u, u ∈ hT.toFinset ↔ (u.comp (algebraMap Fq (Rfin Fq K)) =
      ιS.comp (algebraMap Fq (kStar (Rfin Fq K) K hq r)) ∧ Fr.comp u = u) := fun u => by
    rw [Set.Finite.mem_toFinset]
    exact Iff.rfl
  have hex : ∀ u ∈ hT.toFinset, ∃ F : Pi1 (Rfin Fq K) K, ∃ w : proChart (Rfin Fq K) K (Rfin Fq K) →+* Ω,
      w.comp (algebraMap (Rfin Fq K) _) = u ∧ (∀ b, w (F • b) = Fr (w b)) ∧
        ∀ x, w (incStar (Rfin Fq K) K hq r hQ x) = ιS x := by
    intro u hu
    obtain ⟨hc, hfix⟩ := (hS u).1 hu
    have hu' : ∀ a, Fr (u a) = u a := fun a => RingHom.congr_fun hfix a
    have hfin : (Set.range u).Finite := by
      refine (finite_setOf_pow_eq (F := Ω) hQm).subset ?_
      rintro _ ⟨a, rfl⟩
      show u a ^ (Fintype.card Fq ^ m) = u a
      rw [← hFr]
      exact hu' a
    obtain ⟨w, F, h1, h2, h3⟩ := exists_normFrob (Rfin Fq K) K hq r hQ hφ Fr ιS u hu' hfin
      (fun c => (RingHom.congr_fun hc c).symm)
    exact ⟨F, w, h1, h2, h3⟩
  choose! Fu hFu using hex
  exact ⟨hT.toFinset, Fu, hS, hFu⟩

end PtData

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_GOS_B_Cnt =====
section

/-!
# S4-GOS-B, part Cnt: the twisted Frobenius traces of the perfect complex are `l`-independent point counts

* `exists_ptData_alg`: the point data of `exists_ptData` for `Ω = K̄`, `Fr = z ↦ z ^ (q ^ m)`, `ιS` the inclusion.
* **`ptSeq`**: `ptSeq g m = |C(g)| · #{u ∈ U(𝔽_{q^m}) : π(F_u) ~ g}` (an integer, `0` at `m = 0`), independent of `l`.
* **`pcSeq_eq_ptSeq`**: for `l ∤ q`, `n > 0`, `m > 0`: `pcSeq (ℤ/l^n) … g m = ptSeq g m`
  (`lefschetz_trace_inv_comp` + `lefschetz_count_main`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial

namespace RamanujanPetersson.GOS

noncomputable section

open Places GalCover CurveCoh CP4a PerfectCx Representation HattoriStallings Residue Lefschetz

section Cnt

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable {p e : ℕ} [Fact p.Prime] [CharP K p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)

include he in
/-- `exists_ptData` for `Ω = K̄`. -/
theorem exists_ptData_alg {φ : Pi1 (Rfin Fq K) K} (hφ : IsFrobLift (Rfin Fq K) K (Fintype.card Fq) φ) {m : ℕ}
    (hm : 0 < m) {r : ℕ} (hr : 0 < r) :
    ∃ (S : Finset (Rfin Fq K →+* AlgebraicClosure K)) (Fu : (Rfin Fq K →+* AlgebraicClosure K) → Pi1 (Rfin Fq K) K),
      (∀ u, u ∈ S ↔ (u.comp (algebraMap Fq (Rfin Fq K)) =
          (ιK Fq K hq r).comp (algebraMap Fq (kStar (Rfin Fq K) K hq r)) ∧
        (iterateFrobenius (AlgebraicClosure K) p (e * m)).comp u = u)) ∧
      ∀ u ∈ S, ∃ w : proChart (Rfin Fq K) K (Rfin Fq K) →+* AlgebraicClosure K,
        w.comp (algebraMap (Rfin Fq K) _) = u ∧
          (∀ b, w (Fu u • b) = iterateFrobenius (AlgebraicClosure K) p (e * m) (w b)) ∧
          ∀ x, w (incStar (Rfin Fq K) K hq r (hQ_of hr he) x) = ιK Fq K hq r x :=
  exists_ptData Fq K hq (hQ_of hr he) hφ hm _ (frob_alg Fq K hq m) (ιK Fq K hq r)

/-- `l`-independent twisted point counts `|C(g)| · #{u ∈ U(𝔽_{q^m}) : π(F_u) ~ g}` (`0` at `m = 0`). -/
def ptSeq {φ : Pi1 (Rfin Fq K) K} (hφ : IsFrobLift (Rfin Fq K) K (Fintype.card Fq) φ) {Gf : Type} [Group Gf]
    [Fintype Gf] (π : Pi1 (Rfin Fq K) K →* Gf) (g : Gf) (m : ℕ) : ℤ :=
  if hm : 0 < m then
    (Nat.card {z : Gf // z⁻¹ * g * z = g} : ℤ) *
      (ptCount (exists_ptData_alg Fq K hq he hφ hm (Nat.mul_pos hm (Fintype.card_pos (α := Gf)))).choose
        (fun u => π ((exists_ptData_alg Fq K hq he hφ hm
          (Nat.mul_pos hm (Fintype.card_pos (α := Gf)))).choose_spec.choose u)) g : ℤ)
  else 0

end Cnt

end

end RamanujanPetersson.GOS


end

-- ===== S4.Def_RP_GOS_B_Sub =====
section

/-!
# S4-GOS-B, part Sub: subgroup sums of the point counts (O6b, group theory)

* `ptSet`, `ptFu`: the point data chosen in `ptSeq` (the `𝔽_{q^m}`-points of `U` in `K̄`, normalized Frobenius elements).
* `ptSeq_eq_sum`: `ptSeq γ m = Σ_{u} #{b ∈ Gf | b⁻¹ π(F_u) b = γ}` (`sum_card_conj_eq`).
* `card_mem_eq_sum`: `Σ_{h ∈ H'} #{b | b⁻¹ X b = h} = #{b | b⁻¹ X b ∈ H'}`.
* **`sum_ptSeq_subgroup`**: `Σ_{h ∈ H'} ptSeq h m = Σ_u #{b ∈ Gf | b⁻¹ π(F_u) b ∈ H'}`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial

namespace RamanujanPetersson.GOS

noncomputable section

open Places GalCover CurveCoh CP4a PerfectCx Representation HattoriStallings Residue Lefschetz

section Sub

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable {p e : ℕ} [Fact p.Prime] [CharP K p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)

/-- The `𝔽_{q^m}`-points of `U` chosen in `ptSeq`. -/
def ptSet {φ : Pi1 (Rfin Fq K) K} (hφ : IsFrobLift (Rfin Fq K) K (Fintype.card Fq) φ) (Gf : Type) [Group Gf]
    [Fintype Gf] {m : ℕ} (hm : 0 < m) : Finset (Rfin Fq K →+* AlgebraicClosure K) :=
  (exists_ptData_alg Fq K hq he hφ hm (Nat.mul_pos hm (Fintype.card_pos (α := Gf)))).choose

/-- The normalized Frobenius elements chosen in `ptSeq`. -/
def ptFu {φ : Pi1 (Rfin Fq K) K} (hφ : IsFrobLift (Rfin Fq K) K (Fintype.card Fq) φ) (Gf : Type) [Group Gf]
    [Fintype Gf] {m : ℕ} (hm : 0 < m) : (Rfin Fq K →+* AlgebraicClosure K) → Pi1 (Rfin Fq K) K :=
  (exists_ptData_alg Fq K hq he hφ hm (Nat.mul_pos hm (Fintype.card_pos (α := Gf)))).choose_spec.choose

theorem ptSeq_eq_sum {φ : Pi1 (Rfin Fq K) K} (hφ : IsFrobLift (Rfin Fq K) K (Fintype.card Fq) φ) {Gf : Type}
    [Group Gf] [Fintype Gf] (π : Pi1 (Rfin Fq K) K →* Gf) {m : ℕ} (hm : 0 < m) (γ : Gf) :
    ptSeq Fq K hq he hφ π γ m = ((∑ u ∈ ptSet Fq K hq he hφ Gf hm,
      Nat.card {b : Gf // b⁻¹ * π (ptFu Fq K hq he hφ Gf hm u) * b = γ} : ℕ) : ℤ) := by
  rw [ptSeq, dif_pos hm, ptSet, ptFu, sum_card_conj_eq, Nat.cast_mul]

end Sub

end

end RamanujanPetersson.GOS


end


