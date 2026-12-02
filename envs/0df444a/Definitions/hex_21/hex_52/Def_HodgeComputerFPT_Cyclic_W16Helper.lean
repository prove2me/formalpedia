-- Prove2me | Definitions.hex_21.hex_52.Def_HodgeComputerFPT_Cyclic_W16Helper
-- name    : HodgeComputerFPT_Cyclic_W16Helper
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:16:15.602736+00:00
-- url     : https://prove2.me/theorems/2152f350-709a-56ab-91ba-392273300094
-- title:
--   HodgeComputer definitions: Cyclic W16Helper
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_Cyclic_W16Helper` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptCyclicHomotopy.lean

import Definitions.hex_87.hex_20.Def_HodgeComputerFPT_Cyclic_GlobalAPI
import Definitions.hex_ff.hex_6c.Def_HodgeComputerFormal_CechDeRham_ComplexAPI

set_option autoImplicit false

noncomputable section

open scoped BigOperators
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace HodgeComputer.CechDeRham

namespace FptCyclicHomotopy

universe u

section W16HelperSec

private lemma projBasicOpenSecEquiv_awayEquivOfEq {R A : Type u} [CommRing R] [CommRing A]
    {σ : Type u} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] (e₀ : R ≃+* 𝒜 0)
    {m : ℕ} {x y : A} (hx : x ∈ 𝒜 m) (hy : y ∈ 𝒜 m) (hm : 0 < m) (hxy : x = y)
    (z : ProjSecAway e₀ x) :
    projBasicOpenSecEquiv e₀ hy hm (awayEquivOfEq (𝒜 := 𝒜) hxy z : ProjSecAway e₀ y) =
      secRes (sProj e₀) (le_of_eq (congrArg (Proj.basicOpen 𝒜) hxy.symm))
        (projBasicOpenSecEquiv e₀ hx hm z) := by
  subst hxy
  change projBasicOpenSecEquiv e₀ hx hm z =
    secRes (sProj e₀) (le_refl _) (projBasicOpenSecEquiv e₀ hx hm z)
  rw [secRes_id]; rfl

variable {K : Type u} [Field K] [CharZero K]
variable {H : MvPolynomial (Fin 4) K}

lemma fin_iInf_succ {α : Type*} [CompleteLattice α] {n : ℕ} (U : Fin (n + 1 + 1) → α) :
    (⨅ k : Fin (n + 1 + 1), U k) = U 0 ⊓ ⨅ k : Fin (n + 1), U k.succ := by
  refine le_antisymm (le_inf (iInf_le U 0) (le_iInf fun k => iInf_le U k.succ)) ?_
  refine le_iInf fun k => Fin.cases inf_le_left (fun k' => inf_le_right.trans (iInf_le (fun j => U j.succ) k')) k

omit [CharZero K] in
lemma secPullback_comp {X Y Z : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of K)}
    {sY : Y ⟶ Spec (CommRingCat.of K)} {sZ : Z ⟶ Spec (CommRingCat.of K)}
    {f : X ⟶ Y} {g : Y ⟶ Z} (hf : f ≫ sY = sX) (hg : g ≫ sZ = sY)
    {U : X.Opens} {V : Y.Opens} {W : Z.Opens} (hUV : U ≤ f ⁻¹ᵁ V) (hVW : V ≤ g ⁻¹ᵁ W) :
    (secPullback hf hUV).comp (secPullback hg hVW) =
      secPullback (f := f ≫ g) (by rw [Category.assoc, hg, hf])
        (hUV.trans (Scheme.Hom.preimage_mono f hVW)) := by
  ext x
  have h : g.appLE W V hVW ≫ f.appLE V U hUV =
      (f ≫ g).appLE W U (hUV.trans (Scheme.Hom.preimage_mono f hVW)) :=
    Scheme.Hom.appLE_comp_appLE f g W V U hVW hUV
  exact congrArg (fun φ : Γ(Z, W) ⟶ Γ(X, U) => φ.hom x) h

omit [CharZero K] in
lemma secRes_comp_secPullback {X Y : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of K)}
    {sY : Y ⟶ Spec (CommRingCat.of K)} {f : X ⟶ Y} (hf : f ≫ sY = sX)
    {U U' : X.Opens} {V : Y.Opens} (hU : U' ≤ U) (hUV : U ≤ f ⁻¹ᵁ V) :
    (secRes sX hU).comp (secPullback hf hUV) = secPullback hf (hU.trans hUV) := by
  ext x
  change (f.appLE V U hUV ≫ X.presheaf.map (homOfLE hU).op).hom x =
    (f.appLE V U' (hU.trans hUV)).hom x
  rw [Scheme.Hom.appLE_map]

omit [CharZero K] in
omit [CharZero K] in
lemma secPullback_comp_secRes {X Y : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of K)}
    {sY : Y ⟶ Spec (CommRingCat.of K)} {f : X ⟶ Y} (hf : f ≫ sY = sX)
    {U : X.Opens} {V V' : Y.Opens} (hV : V' ≤ V) (hUV : U ≤ f ⁻¹ᵁ V') :
    (secPullback hf hUV).comp (secRes sY hV) =
      secPullback hf (hUV.trans (Scheme.Hom.preimage_mono f hV)) := by
  ext x
  change (Y.presheaf.map (homOfLE hV).op ≫ f.appLE V' U hUV).hom x =
    (f.appLE V U (hUV.trans (Scheme.Hom.preimage_mono f hV))).hom x
  rw [Scheme.Hom.map_appLE]

omit [CharZero K] in
lemma secPullback_id {X : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of K)}
    (U : X.Opens) (hle : U ≤ 𝟙 X ⁻¹ᵁ U) :
    secPullback (f := 𝟙 X) (Category.id_comp sX) hle = AlgHom.id K (Sec sX U) := by
  ext x
  have hhom : (homOfLE hle : U ⟶ U) = 𝟙 U := Subsingleton.elim _ _
  change (𝟙 Γ(X, U) ≫ X.presheaf.map (homOfLE hle : U ⟶ U).op).hom x = x
  rw [hhom, op_id, X.presheaf.map_id, Category.id_comp]; rfl

lemma opensInter_le_preimage {X Y : Scheme.{u}} (U : FinAffineCover X) (V : FinAffineCover Y)
    (f : X ⟶ Y) (ρ : Fin U.m → Fin V.m) (hρ : ∀ i : Fin U.m, U.open_ i ≤ f ⁻¹ᵁ V.open_ (ρ i))
    {q : ℕ} (α : Fin (q + 1) → Fin U.m) : U.inter α ≤ f ⁻¹ᵁ V.inter (ρ ∘ α) := by
  intro x hx
  rw [Scheme.Hom.mem_preimage]
  simp only [FinAffineCover.inter, mem_opensInter] at hx ⊢
  intro k
  exact hρ (α k) (hx k)

omit [CharZero K] in
lemma pullbackChainMap_pow_three_eq_id {X : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of K)}
    {ω : X ⟶ X} (hωs : ω ≫ sX = sX) (hω3 : ω ≫ ω ≫ ω = 𝟙 X)
    (U : FinAffineCover X) (hU : ∀ i : Fin U.m, U.open_ i ≤ ω ⁻¹ᵁ U.open_ i) :
    let φ := pullbackChainMap hωs U U id hU
    φ.comp (φ.comp φ) = KChainMap.id (cechDeRhamComplex sX U) := by
  intro φ
  have hcomp1 := pullbackChainMap_comp hωs hωs U U U id hU id hU
  have hcomp2 := pullbackChainMap_comp hωs
    (by rw [Category.assoc, hωs, hωs] : (ω ≫ ω) ≫ sX = sX)
    U U U id hU (id ∘ id) (fun i => (hU i).trans (Scheme.Hom.preimage_mono _ (hU (id i))))
  change (pullbackChainMap hωs U U id hU).comp
      ((pullbackChainMap hωs U U id hU).comp (pullbackChainMap hωs U U id hU)) = _
  rw [hcomp1, hcomp2]
  apply KChainMap.ext; intro n; cases n with
  | negSucc _ => exact LinearMap.ext fun _ => rfl
  | ofNat m =>
    refine LinearMap.ext fun c => ?_
    funext p q h α
    have hsec : secPullback (f := ω ≫ ω ≫ ω) (U := U.inter α) (V := U.inter α)
        (by rw [Category.assoc, Category.assoc, hωs, hωs, hωs])
        (by rw [hω3]; exact le_refl _) = AlgHom.id K _ := by
      ext x
      have hcongr : ∀ {f g : X ⟶ X} (hfg : f = g) (hsf : f ≫ sX = sX) (hsg : g ≫ sX = sX)
          (hle_f : U.inter α ≤ f ⁻¹ᵁ U.inter α) (hle_g : U.inter α ≤ g ⁻¹ᵁ U.inter α),
          secPullback hsf hle_f x = secPullback hsg hle_g x := by
        intro f g hfg; subst hfg; intro _ _ _ _; rfl
      rw [hcongr hω3 _ (Category.id_comp _) _ (le_refl _)]
      exact congrArg (fun ψ => ψ x) (secPullback_id (U.inter α) (le_refl _))
    change deRhamMap (secPullback (f := ω ≫ ω ≫ ω) _ _) p (c p q h α) = c p q h α
    rw [hsec, deRhamMap_id, LinearMap.id_apply]

variable (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)

/-- `K`-algebra isomorphism `ProjSecAway (p3ZeroEquiv K) (X_i · G_α) ≃ₐ[K] Sec (sP3 K) (W_α)`. -/
def w16BaseSecEquiv {q : ℕ} (α : Fin (q + 1) → Fin 16) :
    ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X (w16Pair (α 0)).1 * w16InterTail H α) ≃ₐ[K]
      Sec (sP3 K) ((smoothCover16 hS).inter α) :=
  (projBasicOpenSecEquiv (p3ZeroEquiv K)
    (SetLike.mul_mem_graded (mem_P3Grad_X K _) (w16InterTail_mem hS.isHomog α))
    (by omega)).trans
    (secEquivOfEq (sP3 K) (smoothCover16_inter_eq hS α).symm)

/-- `K`-algebra isomorphism `CubicExt (hInAway ...) ≃ₐ[K] Sec (sT K H hS.isHomog) (π⁻¹ W_α)`. -/
def w16CovSecEquiv {q : ℕ} (α : Fin (q + 1) → Fin 16) :
    CubicExt (A := ProjSecAway (p3ZeroEquiv K)
        (MvPolynomial.X (w16Pair (α 0)).1 * w16InterTail H α))
      (hInAway K H hS.isHomog (w16Pair (α 0)).1 (w16InterTail H α)
        (w16InterTail_mem hS.isHomog α)) ≃ₐ[K]
      Sec (sT K H hS.isHomog) ((smoothCover16T hS).inter α) :=
  let _ : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hS.isHomog
  (tkAwayXiGEquivCubicExt K H hS.isHomog (w16Pair (α 0)).1 (w16InterTail H α)
    (w16InterTail_mem hS.isHomog α)).trans
    ((projBasicOpenSecEquiv (tkZeroEquiv K H)
      ((ofBaseGraded K H).map_mem (SetLike.mul_mem_graded (mem_P3Grad_X K _)
        (w16InterTail_mem hS.isHomog α))) (by omega)).trans
      (secEquivOfEq (sT K H hS.isHomog) (smoothCover16T_inter_eq hS α).symm))

lemma smoothCover16T_inter_le_pi_preimage {q : ℕ} (α : Fin (q + 1) → Fin 16) :
    (smoothCover16T hS).inter α ≤ piTK K H hS.isHomog ⁻¹ᵁ (smoothCover16 hS).inter α := by
  let _ : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hS.isHomog
  rw [smoothCover16T_inter_eq hS α, smoothCover16_inter_eq hS α,
      piTK_preimage_basicOpen K H hS.isHomog (by omega) _
        (SetLike.mul_mem_graded (mem_P3Grad_X K _) (w16InterTail_mem hS.isHomog α))]

lemma smoothCover16T_inter_le_omega_preimage {q : ℕ} (α : Fin (q + 1) → Fin 16) :
    (smoothCover16T hS).inter α ≤ omegaTK K H hS.isHomog ζ hζ ⁻¹ᵁ (smoothCover16T hS).inter α := by
  let _ : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hS.isHomog
  rw [smoothCover16T_inter_eq hS α, omegaTK, Proj.map_preimage_basicOpen, omegaGraded_ofBaseGraded]

lemma w16CovSecEquiv_ofBase {q : ℕ} (α : Fin (q + 1) → Fin 16)
    (a : ProjSecAway (p3ZeroEquiv K)
      (MvPolynomial.X (w16Pair (α 0)).1 * w16InterTail H α)) :
    w16CovSecEquiv hS α (CubicExt.ofBase (K := K) a) =
      secPullback (piTK_comp_sP3 K H hS.isHomog) (smoothCover16T_inter_le_pi_preimage hS α)
        (w16BaseSecEquiv hS α a) := by
  let _ : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hS.isHomog
  have hpi := projBasicOpenSecEquiv_piTK K H hS.isHomog (by omega)
    (MvPolynomial.X (w16Pair (α 0)).1 * w16InterTail H α)
    (SetLike.mul_mem_graded (mem_P3Grad_X K _) (w16InterTail_mem hS.isHomog α)) a
  have hres := congrArg (secRes (sT K H hS.isHomog) (le_of_eq (smoothCover16T_inter_eq hS α))) hpi.symm
  have hlhs : w16CovSecEquiv hS α (CubicExt.ofBase (K := K) a) =
      secRes (sT K H hS.isHomog) (le_of_eq (smoothCover16T_inter_eq hS α))
        (projBasicOpenSecEquiv (tkZeroEquiv K H)
          ((ofBaseGraded K H).map_mem (SetLike.mul_mem_graded (mem_P3Grad_X K _)
            (w16InterTail_mem hS.isHomog α))) (by omega)
          (projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H)
            (ofBaseGraded_zeroEquiv K H)
            (MvPolynomial.X (w16Pair (α 0)).1 * w16InterTail H α) a)) := by
    change secRes (sT K H hS.isHomog) (le_of_eq (smoothCover16T_inter_eq hS α))
      (projBasicOpenSecEquiv (tkZeroEquiv K H)
        ((ofBaseGraded K H).map_mem (SetLike.mul_mem_graded (mem_P3Grad_X K _)
          (w16InterTail_mem hS.isHomog α))) (by omega)
        (tkAwayXiGEquivCubicExt K H hS.isHomog (w16Pair (α 0)).1 (w16InterTail H α)
          (w16InterTail_mem hS.isHomog α) (CubicExt.ofBase (K := K) a))) = _
    rw [tkAwayXiGEquivCubicExt_ofBase]
  let y : Sec (sP3 K) (Proj.basicOpen (P3Grad K) (MvPolynomial.X (w16Pair (α 0)).1 * w16InterTail H α)) :=
    projBasicOpenSecEquiv (p3ZeroEquiv K)
      (SetLike.mul_mem_graded (mem_P3Grad_X K _) (w16InterTail_mem hS.isHomog α)) (by omega) a
  have h1 : (secRes (sT K H hS.isHomog) (le_of_eq (smoothCover16T_inter_eq hS α))).comp
      (secPullback (piTK_comp_sP3 K H hS.isHomog)
        (piTK_preimage_basicOpen K H hS.isHomog (by omega) _
          (SetLike.mul_mem_graded (mem_P3Grad_X K _) (w16InterTail_mem hS.isHomog α))).ge) =
      (secPullback (piTK_comp_sP3 K H hS.isHomog) (smoothCover16T_inter_le_pi_preimage hS α)).comp
        (secRes (sP3 K) (le_of_eq (smoothCover16_inter_eq hS α))) := by
    rw [secRes_comp_secPullback, secPullback_comp_secRes]
  exact (hlhs.trans hres).trans (congrArg (fun φ => φ y) h1)

lemma w16CovSecEquiv_deckAut {q : ℕ} (α : Fin (q + 1) → Fin 16)
    (x : CubicExt (A := ProjSecAway (p3ZeroEquiv K)
        (MvPolynomial.X (w16Pair (α 0)).1 * w16InterTail H α))
      (hInAway K H hS.isHomog (w16Pair (α 0)).1 (w16InterTail H α)
        (w16InterTail_mem hS.isHomog α))) :
    w16CovSecEquiv hS α (CubicExt.deckAut ζ (zeta_cube hζ) x) =
      secPullback (omegaTK_comp_sT K H hS.isHomog ζ hζ) (smoothCover16T_inter_le_omega_preimage hS ζ hζ α)
        (w16CovSecEquiv hS α x) := by
  let _ : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hS.isHomog
  have hfix := omegaGraded_ofBaseGraded K H ζ hζ (MvPolynomial.X (w16Pair (α 0)).1 * w16InterTail H α)
  have hdeg := (ofBaseGraded K H).map_mem (SetLike.mul_mem_graded (mem_P3Grad_X K (w16Pair (α 0)).1)
    (w16InterTail_mem hS.isHomog α))
  have hcast := projBasicOpenSecEquiv_awayEquivOfEq (tkZeroEquiv K H)
    hdeg ((omegaGraded K H ζ hζ).map_mem hdeg) (by omega) hfix.symm
    (tkAwayXiGEquivCubicExt K H hS.isHomog (w16Pair (α 0)).1 (w16InterTail H α)
      (w16InterTail_mem hS.isHomog α) (CubicExt.deckAut ζ (zeta_cube hζ) x))
  rw [tkAwayXiGEquivCubicExt_deckAut] at hcast
  have hmap := projBasicOpenSecEquiv_map (tkZeroEquiv K H) (tkZeroEquiv K H)
    (omegaGraded K H ζ hζ)
    (irrelevant_le_map_of_graded_bij (omegaGraded K H ζ hζ) (omegaGraded_bijective K H ζ hζ))
    (omegaGraded_zeroEquiv K H ζ hζ)
    (omegaTK_comp_sT K H hS.isHomog ζ hζ) hdeg (by omega)
    (Proj.map_preimage_basicOpen _ _ _).ge
    (tkAwayXiGEquivCubicExt K H hS.isHomog (w16Pair (α 0)).1 (w16InterTail H α)
      (w16InterTail_mem hS.isHomog α) x)
  let y1 : Sec (sT K H hS.isHomog) (Proj.basicOpen (cyclicGrading K H)
      (ofBaseGraded K H (MvPolynomial.X (w16Pair (α 0)).1 * w16InterTail H α))) :=
    projBasicOpenSecEquiv (tkZeroEquiv K H) hdeg (by omega)
      (tkAwayXiGEquivCubicExt K H hS.isHomog (w16Pair (α 0)).1 (w16InterTail H α)
        (w16InterTail_mem hS.isHomog α) (CubicExt.deckAut ζ (zeta_cube hζ) x))
  let y2 : Sec (sT K H hS.isHomog) (Proj.basicOpen (cyclicGrading K H)
      (ofBaseGraded K H (MvPolynomial.X (w16Pair (α 0)).1 * w16InterTail H α))) :=
    projBasicOpenSecEquiv (tkZeroEquiv K H) hdeg (by omega)
      (tkAwayXiGEquivCubicExt K H hS.isHomog (w16Pair (α 0)).1 (w16InterTail H α)
        (w16InterTail_mem hS.isHomog α) x)
  have hle_ω : Proj.basicOpen (cyclicGrading K H)
        (omegaGraded K H ζ hζ (ofBaseGraded K H (MvPolynomial.X (w16Pair (α 0)).1 * w16InterTail H α))) ≤
      omegaTK K H hS.isHomog ζ hζ ⁻¹ᵁ Proj.basicOpen (cyclicGrading K H)
        (ofBaseGraded K H (MvPolynomial.X (w16Pair (α 0)).1 * w16InterTail H α)) :=
    (Proj.map_preimage_basicOpen _ _ _).ge
  have hcast' : secPullback (omegaTK_comp_sT K H hS.isHomog ζ hζ) hle_ω y2 =
      secRes (sT K H hS.isHomog) (le_of_eq (congrArg (Proj.basicOpen (cyclicGrading K H)) hfix.symm.symm)) y1 :=
    hmap.trans hcast
  have hres := congrArg (secRes (sT K H hS.isHomog)
    (le_of_eq ((smoothCover16T_inter_eq hS α).trans (congrArg (Proj.basicOpen (cyclicGrading K H)) hfix.symm)))) hcast'
  have hres2 : (secRes (sT K H hS.isHomog)
      (le_of_eq ((smoothCover16T_inter_eq hS α).trans (congrArg (Proj.basicOpen (cyclicGrading K H)) hfix.symm)))).comp
      (secRes (sT K H hS.isHomog) (le_of_eq (congrArg (Proj.basicOpen (cyclicGrading K H)) hfix.symm.symm))) =
      secRes (sT K H hS.isHomog) (le_of_eq (smoothCover16T_inter_eq hS α)) :=
    secRes_comp _ _ _
  have hcomm_res : (secRes (sT K H hS.isHomog)
      (le_of_eq ((smoothCover16T_inter_eq hS α).trans (congrArg (Proj.basicOpen (cyclicGrading K H)) hfix.symm)))).comp
      (secPullback (omegaTK_comp_sT K H hS.isHomog ζ hζ) hle_ω) =
      (secPullback (omegaTK_comp_sT K H hS.isHomog ζ hζ) (smoothCover16T_inter_le_omega_preimage hS ζ hζ α)).comp
      (secRes (sT K H hS.isHomog) (le_of_eq (smoothCover16T_inter_eq hS α))) := by
    rw [secRes_comp_secPullback, secPullback_comp_secRes]
  exact ((congrArg (fun φ => φ y1) hres2).symm.trans hres.symm).trans (congrArg (fun φ => φ y2) hcomm_res)

lemma smoothCover16T_le_pi_preimage (a : Fin (smoothCover16T hS).m) :
    (smoothCover16T hS).open_ a ≤ piTK K H hS.isHomog ⁻¹ᵁ (smoothCover16 hS).open_ (id a) := by
  let _ : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hS.isHomog
  change Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H (w16Poly H a)) ≤
    piTK K H hS.isHomog ⁻¹ᵁ Proj.basicOpen (P3Grad K) (w16Poly H a)
  rw [piTK_preimage_basicOpen K H hS.isHomog (w16PolyDeg_pos a) (w16Poly H a) (w16Poly_mem hS.isHomog a)]

lemma smoothCover16T_le_omega_preimage (a : Fin (smoothCover16T hS).m) :
    (smoothCover16T hS).open_ a ≤ omegaTK K H hS.isHomog ζ hζ ⁻¹ᵁ (smoothCover16T hS).open_ (id a) := by
  let _ : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hS.isHomog
  change Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H (w16Poly H a)) ≤
    omegaTK K H hS.isHomog ζ hζ ⁻¹ᵁ Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H (w16Poly H a))
  rw [omegaTK, Proj.map_preimage_basicOpen, omegaGraded_ofBaseGraded]

/-- Deck automorphism chain map `ω_T^*` on `smoothCover16T`. -/
def omegaW16ChainMap :
    KChainMap (cechDeRhamComplex (sT K H hS.isHomog) (smoothCover16T hS))
      (cechDeRhamComplex (sT K H hS.isHomog) (smoothCover16T hS)) :=
  pullbackChainMap (omegaTK_comp_sT K H hS.isHomog ζ hζ) (smoothCover16T hS) (smoothCover16T hS) id
    (smoothCover16T_le_omega_preimage hS ζ hζ)

lemma omegaW16ChainMap_pow_three :
    (omegaW16ChainMap hS ζ hζ).comp ((omegaW16ChainMap hS ζ hζ).comp (omegaW16ChainMap hS ζ hζ)) =
      KChainMap.id (cechDeRhamComplex (sT K H hS.isHomog) (smoothCover16T hS)) :=
  pullbackChainMap_pow_three_eq_id (omegaTK_comp_sT K H hS.isHomog ζ hζ) (omegaTK_pow_three K H hS.isHomog ζ hζ)
    (smoothCover16T hS) (smoothCover16T_le_omega_preimage hS ζ hζ)

lemma smoothCover16TH_inter_eq_preimage {q : ℕ} (α : Fin (q + 1) → Fin 16) :
    (smoothCover16TH hS).inter α = (openTH hS.isHomog).ι ⁻¹ᵁ (smoothCover16T hS).inter α := by
  have hpre_iInf : ∀ {n : ℕ} (U : Fin (n + 1) → (CyclicThreefold K H hS.isHomog).Opens),
      (openTH hS.isHomog).ι ⁻¹ᵁ (⨅ k : Fin (n + 1), U k) =
        ⨅ k : Fin (n + 1), (openTH hS.isHomog).ι ⁻¹ᵁ U k := by
    intro n
    induction n with
    | zero => intro U; simp
    | succ n' ih =>
      intro U
      rw [fin_iInf_succ, fin_iInf_succ, ← ih (fun k => U k.succ)]
      rfl
  exact (hpre_iInf (fun k => (smoothCover16T hS).open_ (α k))).symm

/-- Helper: `openTH.ι ''ᵁ (smoothCover16TH hS).inter α = D_+(ofBase (X_i · (G_α · H)))`! -/
lemma smoothCover16TH_inter_image_eq {q : ℕ} (α : Fin (q + 1) → Fin 16) :
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hS.isHomog
    (openTH hS.isHomog).ι ''ᵁ (smoothCover16TH hS).inter α =
      Proj.basicOpen (cyclicGrading K H)
        (ofBaseGraded K H (MvPolynomial.X (w16Pair (α 0)).1 * (w16InterTail H α * H))) := by
  let _ : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hS.isHomog
  rw [smoothCover16TH_inter_eq_preimage hS α, Scheme.Hom.image_preimage_eq_opensRange_inf,
      Scheme.Opens.opensRange_ι, openTH_eq_basicOpen hS.isHomog, smoothCover16T_inter_eq hS α,
      inf_comm, ← Proj.basicOpen_mul, ← map_mul, mul_assoc]

/-- `K`-algebra isomorphism `CubicExt (hInAway i (G_α · H)) ≃ₐ[K] Sec (sTH) ((smoothCover16TH).inter α)`. -/
def w16CovHSecEquiv {q : ℕ} (α : Fin (q + 1) → Fin 16) :
    CubicExt (A := ProjSecAway (p3ZeroEquiv K)
        (MvPolynomial.X (w16Pair (α 0)).1 * (w16InterTail H α * H)))
      (hInAway K H hS.isHomog (w16Pair (α 0)).1 (w16InterTail H α * H)
        (SetLike.mul_mem_graded (w16InterTail_mem hS.isHomog α) (mem_P3Grad_of_isHomog K hS.isHomog))) ≃ₐ[K]
      Sec (sTH hS.isHomog) ((smoothCover16TH hS).inter α) :=
  let _ : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hS.isHomog
  (tkAwayXiGEquivCubicExt K H hS.isHomog (w16Pair (α 0)).1 (w16InterTail H α * H)
    (SetLike.mul_mem_graded (w16InterTail_mem hS.isHomog α) (mem_P3Grad_of_isHomog K hS.isHomog))).trans
    ((projBasicOpenSecEquiv (tkZeroEquiv K H)
      ((ofBaseGraded K H).map_mem (SetLike.mul_mem_graded (mem_P3Grad_X K _)
        (SetLike.mul_mem_graded (w16InterTail_mem hS.isHomog α) (mem_P3Grad_of_isHomog K hS.isHomog)))) (by omega)).trans
      (secEquivOfOpenImmersion (sT K H hS.isHomog) (openTH hS.isHomog)
        ((smoothCover16TH hS).inter α) _ (smoothCover16TH_inter_image_eq hS α)))

lemma smoothCover16TH_le_omega_preimage (a : Fin (smoothCover16TH hS).m) :
    (smoothCover16TH hS).open_ a ≤ omegaTH hS ζ hζ ⁻¹ᵁ (smoothCover16TH hS).open_ (id a) := by
  intro x hx
  change (omegaTH hS ζ hζ).base x ∈ (openTH hS.isHomog).ι ⁻¹ᵁ (smoothCover16T hS).open_ a
  change ((omegaTH hS ζ hζ ≫ (openTH hS.isHomog).ι).base x) ∈ (smoothCover16T hS).open_ a
  rw [omegaTH_comp_ι]
  change ((openTH hS.isHomog).ι.base x) ∈ omegaTK K H hS.isHomog ζ hζ ⁻¹ᵁ (smoothCover16T hS).open_ a
  let _ : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hS.isHomog
  change ((openTH hS.isHomog).ι.base x) ∈
    omegaTK K H hS.isHomog ζ hζ ⁻¹ᵁ Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H (w16Poly H a))
  rw [omegaTK, Proj.map_preimage_basicOpen, omegaGraded_ofBaseGraded]
  exact hx

/-- `ω_T^*` chain map on `smoothCover16TH`. -/
def omegaW16THChainMap :
    KChainMap (cechDeRhamComplex (sTH hS.isHomog) (smoothCover16TH hS))
      (cechDeRhamComplex (sTH hS.isHomog) (smoothCover16TH hS)) :=
  pullbackChainMap (omegaTH_comp_sTH hS ζ hζ) (smoothCover16TH hS) (smoothCover16TH hS) id
    (smoothCover16TH_le_omega_preimage hS ζ hζ)

lemma omegaW16THChainMap_pow_three :
    (omegaW16THChainMap hS ζ hζ).comp ((omegaW16THChainMap hS ζ hζ).comp (omegaW16THChainMap hS ζ hζ)) =
      KChainMap.id (cechDeRhamComplex (sTH hS.isHomog) (smoothCover16TH hS)) :=
  pullbackChainMap_pow_three_eq_id (omegaTH_comp_sTH hS ζ hζ) (omegaTH_pow_three hS ζ hζ)
    (smoothCover16TH hS) (smoothCover16TH_le_omega_preimage hS ζ hζ)

/-- Restriction chain map `j^* : cechDeRhamComplex sT (W_16^T) → cechDeRhamComplex sTH (W_16^{TH})`. -/
def resOpenTHW16ChainMap :
    KChainMap (cechDeRhamComplex (sT K H hS.isHomog) (smoothCover16T hS))
      (cechDeRhamComplex (sTH hS.isHomog) (smoothCover16TH hS)) :=
  pullbackChainMap (sX := sTH hS.isHomog) (f := (openTH hS.isHomog).ι) rfl (smoothCover16TH hS)
    (smoothCover16T hS) id (fun _ => le_refl _)

omit [CharZero K] in
lemma pullbackChainMap_comm_of_hom_eq {X Y : Scheme.{u}}
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {j : X ⟶ Y} {ωY : Y ⟶ Y} {ωX : X ⟶ X}
    (hjs : j ≫ sY = sX) (hωYs : ωY ≫ sY = sY) (hωXs : ωX ≫ sX = sX)
    (hωj : ωX ≫ j = j ≫ ωY)
    (U : FinAffineCover Y) (V : FinAffineCover X)
    (ρ : Fin V.m → Fin U.m)
    (hj : ∀ i : Fin V.m, V.open_ i ≤ j ⁻¹ᵁ U.open_ (ρ i))
    (hωY : ∀ i : Fin U.m, U.open_ i ≤ ωY ⁻¹ᵁ U.open_ i)
    (hωX : ∀ i : Fin V.m, V.open_ i ≤ ωX ⁻¹ᵁ V.open_ i) :
    (pullbackChainMap hωXs V V id hωX).comp (pullbackChainMap hjs V U ρ hj) =
      (pullbackChainMap hjs V U ρ hj).comp (pullbackChainMap hωYs U U id hωY) := by
  have h1 := pullbackChainMap_comp hωXs hjs V V U id hωX ρ hj
  have h2 := pullbackChainMap_comp hjs hωYs V U U ρ hj id hωY
  rw [h1, h2]
  apply KChainMap.ext; intro n; cases n with
  | negSucc _ => exact LinearMap.ext fun _ => rfl
  | ofNat m =>
    refine LinearMap.ext fun c => ?_
    funext p q h α
    have hcongr : ∀ {f g : X ⟶ Y} (hfg : f = g) (hsf : f ≫ sY = sX) (hsg : g ≫ sY = sX)
        (hle_f : V.inter α ≤ f ⁻¹ᵁ U.inter (ρ ∘ α)) (hle_g : V.inter α ≤ g ⁻¹ᵁ U.inter (ρ ∘ α)),
        deRhamMap (secPullback hsf hle_f) p (c p q h (ρ ∘ α)) =
          deRhamMap (secPullback hsg hle_g) p (c p q h (ρ ∘ α)) := by
      intro f g hfg; subst hfg; intro _ _ _ _; rfl
    exact hcongr hωj _ _ _ _

lemma resOpenTHW16_comm_omega :
    (omegaW16THChainMap hS ζ hζ).comp (resOpenTHW16ChainMap hS) =
      (resOpenTHW16ChainMap hS).comp (omegaW16ChainMap hS ζ hζ) :=
  pullbackChainMap_comm_of_hom_eq (sX := sTH hS.isHomog) (j := (openTH hS.isHomog).ι) rfl
    (omegaTK_comp_sT K H hS.isHomog ζ hζ) (omegaTH_comp_sTH hS ζ hζ) (omegaTH_comp_ι hS ζ hζ)
    (smoothCover16T hS) (smoothCover16TH hS) id (fun _ => le_refl _)
    (smoothCover16T_le_omega_preimage hS ζ hζ) (smoothCover16TH_le_omega_preimage hS ζ hζ)

lemma smoothCover16TH_inter_le_omega_preimage {q : ℕ} (α : Fin (q + 1) → Fin 16) :
    (smoothCover16TH hS).inter α ≤ omegaTH hS ζ hζ ⁻¹ᵁ (smoothCover16TH hS).inter α := by
  rw [smoothCover16TH_inter_eq_preimage hS α]
  intro x hx
  change ((omegaTH hS ζ hζ ≫ (openTH hS.isHomog).ι).base x) ∈ (smoothCover16T hS).inter α
  rw [omegaTH_comp_ι]
  exact smoothCover16T_inter_le_omega_preimage hS ζ hζ α hx

lemma smoothCover16TH_inter_le_j_preimage {q : ℕ} (α : Fin (q + 1) → Fin 16) :
    (smoothCover16TH hS).inter α ≤ (openTH hS.isHomog).ι ⁻¹ᵁ (smoothCover16T hS).inter α :=
  le_of_eq (smoothCover16TH_inter_eq_preimage hS α)

end W16HelperSec

/-- Internal Prop bundle for local chart `ζ`-eigenspace QI on `W_16`. -/
structure ResOpenTHLocalQIProp : Prop where
  resOpenTHW16_local_eigen_isQuasiIso : ∀ {K : Type u} [Field K] [CharZero K]
    {H : MvPolynomial (Fin 4) K} (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (q : ℕ) (α : Fin (q + 1) → Fin 16),
    let ω1_loc := secPullback (omegaTK_comp_sT K H hS.isHomog ζ hζ)
      (smoothCover16T_inter_le_omega_preimage hS ζ hζ α)
    let ω2_loc := secPullback (omegaTH_comp_sTH hS ζ hζ)
      (smoothCover16TH_inter_le_omega_preimage hS ζ hζ α)
    let j_loc := secPullback (f := (openTH hS.isHomog).ι) rfl
      (smoothCover16TH_inter_le_j_preimage hS α)
    ∀ hchain : (deRhamComplexMap ω2_loc).comp (deRhamComplexMap j_loc) =
        (deRhamComplexMap j_loc).comp (deRhamComplexMap ω1_loc),
      (eigenChainMap (ωC := deRhamComplexMap ω1_loc) (ωD := deRhamComplexMap ω2_loc)
        (deRhamComplexMap j_loc) hchain ζ).IsQuasiIso

/-- Internal Prop bundle for global `W_16` `ζ`-eigenspace QI. -/
structure ResOpenTHGlobalQIProp : Prop where
  resOpenTHW16_eigen_isQuasiIso : ∀ {K : Type u} [Field K] [CharZero K]
    {H : MvPolynomial (Fin 4) K} (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0),
    (eigenChainMap
      (ωC := omegaW16ChainMap hS ζ hζ)
      (ωD := omegaW16THChainMap hS ζ hζ)
      (resOpenTHW16ChainMap hS)
      (resOpenTHW16_comm_omega hS ζ hζ)
      ζ).IsQuasiIso

end FptCyclicHomotopy


