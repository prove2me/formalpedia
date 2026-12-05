-- Prove2me | Definitions.hex_0f.hex_d7.Def_WeilConjectures_Etale_P1BaseChangeStalk
-- name    : WeilConjectures_Etale_P1BaseChangeStalk
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:27:16.363619+00:00
-- url     : https://prove2.me/theorems/0fd72cf3-a3b1-5255-a9df-b0983cf593f0
-- title:
--   Torsion pullbacks and the projective line over the strict henselization
-- statement:
--   - Pullback of abelian étale sheaves is additive (instance) and preserves torsion sheaves when the target is quasi-compact quasi-separated.
--   - For an isomorphism $e:Z\to X$, the comparison `tau e` is an isomorphism (instance) and restriction along $e$ is bijective on cohomology.
--   - For a geometric point $s$ of $\operatorname{Spec}A$: $\mathcal O^{sh}_s$ is an $A$-algebra (instance `algebraOSh`); $\mathbb P^1_{\mathcal O^{sh}_s}$ is the base change of $\mathbb P^1_A$ along $\operatorname{Spec}\mathcal O^{sh}_s\to\operatorname{Spec}A$ (`isPullback_tc`, `yshIso`); `yshEquiv` transports cohomology along this identification.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_fd.hex_9a.Def_WeilConjectures_Etale_CohPullbackIso
import Definitions.hex_98.hex_d6.Def_WeilConjectures_Etale_P1BaseChange
import Definitions.hex_a0.hex_d9.Def_WeilConjectures_Etale_ProLimitStalk

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Torsion pullbacks and the projective line over the strict henselization -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.P1BaseChange

open WeilConjectures.Etale.HenselPair WeilConjectures.ProjLine
open WeilConjectures.Etale.ProperBaseChangeP1 WeilConjectures.Etale.LambdaInj

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

section Torsion

variable {X Y : Scheme.{u}} (i : Y ⟶ X)

/-- Pullback of abelian étale sheaves is additive. Registered as an instance. -/
instance pullback_additive' : (smallEtalePullback i).Additive :=
  Functor.additive_of_preserves_binary_products _

lemma nsmul_id_pullback {G : SmallEtaleAbelianSheaf X} {N : ℕ} (h : N • 𝟙 G = 0) :
    N • 𝟙 ((smallEtalePullback i).obj G) = 0 := by
  rw [← (smallEtalePullback i).map_id, ← Functor.map_nsmul, h, Functor.map_zero]

theorem isTorsionSheaf_pullback [CompactSpace Y] [QuasiSeparatedSpace Y]
    {F : SmallEtaleAbelianSheaf X} (hF : IsTorsionSheaf F) :
    IsTorsionSheaf ((smallEtalePullback i).obj F) := by
  let L := smallEtalePullback i
  obtain ⟨hc⟩ := isColimit_torsCocone hF
  have : PreservesColimitsOfSize.{u + 1, u + 1} L :=
    (smallEtalePullbackPushforwardAdjunction i).leftAdjoint_preservesColimits
  have hc' : IsColimit (L.mapCocone (torsCocone F)) := isColimitOfPreserves L hc
  intro U s
  let R : Sieve U :=
    { arrows := fun V f ↦ ∃ n : ℕ, 0 < n ∧ n • (L.obj F).obj.map f.op s = 0
      downward_closed := by
        rintro V W f ⟨n, hn, hn'⟩ g
        refine ⟨n, hn, ?_⟩
        rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply, ← map_nsmul, hn', map_zero] }
  refine ⟨R, ?_, fun V f hf ↦ hf⟩
  refine TorsionColim.mem_of_affine R fun W a hW ↦ ?_
  suffices ha : R a by
    rw [Sieve.pullback_eq_top_of_mem R ha]
    exact (Scheme.smallEtaleTopology Y).top_mem W
  have hsec : CohColim.SecColim (L.mapCocone (torsCocone F)) W :=
    CohColim.secColim_qcqsL hc' ⟨inferInstance, inferInstance⟩
  obtain ⟨k, t, ht⟩ := CohColim.sec_exists_rep hsec ((L.obj F).obj.map a.op s)
  let N := k.down.factorial
  have hN : 0 < N := Nat.factorial_pos _
  refine ⟨N, hN, ?_⟩
  have h0 : N • 𝟙 (L.obj (tors F N)) = 0 := nsmul_id_pullback i (nsmul_id_tors F N)
  have ht0 : N • t = 0 := by
    have := nsmul_app (𝟙 (L.obj (tors F N))) N (op W) t
    rw [h0] at this
    exact this.symm
  have h1 : ((L.mapCocone (torsCocone F)).ι.app k).hom.app (op W) (N • t) = 0 := by
    rw [ht0, map_zero]
  rw [map_nsmul] at h1
  rw [← ht]
  exact h1

end Torsion

section Iso

variable {X Z : Scheme.{u}} (e : Z ⟶ X) [IsIso e]

/-- The comparison of free sheaves on final objects along an isomorphism is an isomorphism. Registered as an instance. -/
instance isIso_tau : IsIso (GabberAffine.tau e) := by
  rw [GabberAffine.tau]
  infer_instance

theorem bijective_res_of_isIso (F : SmallEtaleAbelianSheaf X) (q : ℕ) :
    Function.Bijective (GabberAffine.res e F q) := by
  have h1 := CohPb.mapExactFunctor_bijective_of_iso (smallEtalePullback e)
    (smallEtalePullback (inv e)) (CohPb.pullbackCompInvIso e)
    (CohPb.pullbackInvCompIso e) (freeSheaf (smallEtaleSiteTopology X) (topEtale X)) F q
  have h2 := CohPb.ext_precomp_bijective (asIso (GabberAffine.tau e))
    (Y := (smallEtalePullback e).obj F) q
  exact h2.comp h1

end Iso

section Stalk

variable {A : Type u} [CommRing A] {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (s : Spec (.of Ω) ⟶ Spec (.of A))

/-- The strict henselization at a point of `Spec A` as an `A`-algebra. Registered as an instance. -/
instance algebraOSh : Algebra A (OSh s) := (Spec.preimage (ShStalk.tc s)).hom.toAlgebra

lemma specMap_algebraMap_OSh :
    Spec.map (CommRingCat.ofHom (algebraMap A (OSh s))) = ShStalk.tc s :=
  Spec.map_preimage _

/-- The projection of the projective line is quasi-separated. Registered as an instance. -/
instance instQuasiSeparatedpi : QuasiSeparated (P1.π A) := inferInstance

theorem isPullback_tc :
    IsPullback (P1.bcMap A (OSh s)) (P1.π (OSh s)) (P1.π A) (ShStalk.tc s) := by
  have h := P1.isPullback_bcMap A (OSh s)
  rw [specMap_algebraMap_OSh] at h
  exact h

/-- The projective line over the strict henselization as a base change of the projective line over `A`. -/
def yshIso : P1 (OSh s) ≅ ShStalk.Ysh s (P1.π A) := (isPullback_tc s).isoPullback

lemma yshIso_hom_psh : (yshIso s).hom ≫ ShStalk.psh s (P1.π A) = P1.bcMap A (OSh s) :=
  (isPullback_tc s).isoPullback_hom_fst

/-- Cohomology transported along the identification of the base-changed projective line. -/
def yshEquiv (q : ℕ) (F : SmallEtaleAbelianSheaf (P1 A)) :
    Ext (freeSheaf (Scheme.smallEtaleTopology (ShStalk.Ysh s (P1.π A)))
        (ProLim.topEt (ShStalk.Ysh s (P1.π A))))
      ((pstar (ShStalk.psh s (P1.π A))).obj F) q ≃+
    Ext (freeSheaf (smallEtaleSiteTopology (P1 (OSh s))) (topEtale _))
      ((smallEtalePullback (P1.bcMap A (OSh s))).obj F) q :=
  let p := ShStalk.psh s (P1.π A)
  let e := (yshIso s).hom
  let φ₁ : (pstar p).obj F ≅ (smallEtalePullback p).obj F := (CohPb.pstarIso p).app F
  let φ₂ : (smallEtalePullback e).obj ((smallEtalePullback p).obj F) ≅
      (smallEtalePullback (P1.bcMap A (OSh s))).obj F :=
    ((smallEtalePullbackComp e p).app F).symm ≪≫
      eqToIso (congrArg (fun g ↦ (smallEtalePullback g).obj F) (yshIso_hom_psh s))
  (AddEquiv.ofBijective (CohColim.push φ₁.hom)
      (CohPb.ext_postcomp_bijective φ₁ q)).trans <|
    (AddEquiv.ofBijective (GabberAffine.res e ((smallEtalePullback p).obj F) q)
      (bijective_res_of_isIso e _ q)).trans <|
    AddEquiv.ofBijective (CohColim.push φ₂.hom) (CohPb.ext_postcomp_bijective φ₂ q)

end Stalk

end WeilConjectures.Etale.P1BaseChange


