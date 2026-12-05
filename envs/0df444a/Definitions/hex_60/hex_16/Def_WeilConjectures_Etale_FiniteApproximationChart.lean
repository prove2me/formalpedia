-- Prove2me | Definitions.hex_60.hex_16.Def_WeilConjectures_Etale_FiniteApproximationChart
-- name    : WeilConjectures_Etale_FiniteApproximationChart
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:21:18.65342+00:00
-- url     : https://prove2.me/theorems/6016bb87-e164-5010-85db-3c4c08d53527
-- title:
--   Transport of maps of locally constant functions along cartesian squares
-- statement:
--   Let $f:X'\to X$ factor as $X'\xrightarrow{h}Y\xrightarrow{\pi}X$, and let $v:V\to X$. For a base change $a:S\to X$ with cartesian squares $K=X'\times_XS$, $B=Y\times_XS$ and an isomorphism $P\cong V$ over $S$, the map $V\times_XX'\to V\times_XY$ induced by $h$ is identified with the corresponding map over $S$ (`transport_mapPB`); so injectivity and surjectivity of pullback of locally constant functions along it transfer from the square over $S$ (`injective_lcComap_transport`, `surjective_lcComap_transport`). For $v$ étale with affine source mapping into an affine open $W$, the ring map $\Gamma(X,W)\to\Gamma(V,\top)$ is étale and $v$ is the spectrum of this map followed by $W\hookrightarrow X$.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6e.hex_ea.Def_WeilConjectures_Etale_IntegralMultiplesRelativeSpec
import Definitions.hex_39.hex_10.Def_WeilConjectures_Etale_SubalgebraPushforwardEmbedding

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Transport of maps of locally constant functions along cartesian squares -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.Etale.EmbedGlobal

open HenselPair (specAlg lcComap)
open WeilConjectures.Etale.Embed (mapPB specAlg_comp_specAlg)

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

section Transport

variable {X X' Y S P K B V : Scheme.{u}} {a : S ⟶ X} {f : X' ⟶ X} {π : Y ⟶ X} {h : X' ⟶ Y}
  {v : V ⟶ X} {p : P ⟶ S}

lemma isPullback_transport {jK : K ⟶ X'} {kK : K ⟶ S} (hK : IsPullback jK kK f a)
    (c : P ≅ V) (hc : c.hom ≫ v = p ≫ a) :
    IsPullback (pullback.fst p kK ≫ c.hom) (pullback.snd p kK ≫ jK) v f := by
  have h1 := ((IsPullback.of_hasPullback p kK).flip.paste_horiz hK).flip
  refine h1.of_iso (Iso.refl _) c (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp
  · simp
  · simp [hc]
  · simp

variable (hh : h ≫ π = f) {jK : K ⟶ X'} {kK : K ⟶ S} (hK : IsPullback jK kK f a)
  {jB : B ⟶ Y} {kB : B ⟶ S} (hB : IsPullback jB kB π a)
  {l : K ⟶ B} (hl : l ≫ kB = kK) (hjl : jK ≫ h = l ≫ jB) (c : P ≅ V) (hc : c.hom ≫ v = p ≫ a)

include hjl in

theorem transport_mapPB :
    mapPB v f π h hh = (isPullback_transport hK c hc).isoPullback.inv ≫ mapPB p kK kB l hl ≫
      (isPullback_transport hB c hc).isoPullback.hom := by
  rw [Iso.eq_inv_comp]
  apply pullback.hom_ext
  · simp only [Category.assoc, mapPB, pullback.lift_fst, Category.comp_id,
      IsPullback.isoPullback_hom_fst, pullback.lift_fst_assoc]
  · simp only [Category.assoc, mapPB, pullback.lift_snd, IsPullback.isoPullback_hom_snd,
      pullback.lift_snd_assoc]
    rw [IsPullback.isoPullback_hom_snd_assoc, Category.assoc, hjl]

include hjl in
theorem lcComap_transport (E : Type*) (F : LocallyConstant ↥(pullback v π : Scheme.{u}) E) :
    lcComap E (mapPB v f π h hh) F =
      lcComap E (isPullback_transport hK c hc).isoPullback.inv
        (lcComap E (mapPB p kK kB l hl)
          (lcComap E (isPullback_transport hB c hc).isoPullback.hom F)) := by
  rw [transport_mapPB hh hK hB hl hjl c hc, HenselPair.lcComap_comp, HenselPair.lcComap_comp]

include hK hB hjl hc in
theorem injective_lcComap_transport (E : Type*)
    (H : Function.Injective (lcComap E (mapPB p kK kB l hl))) :
    Function.Injective (lcComap E (mapPB v f π h hh)) := by
  intro F₁ F₂ e
  rw [lcComap_transport hh hK hB hl hjl c hc, lcComap_transport hh hK hB hl hjl c hc] at e
  exact (HenselPair.bijective_lcComap_of_isIso E _).1
    (H ((HenselPair.bijective_lcComap_of_isIso E _).1 e))

include hB hjl in
theorem surjective_lcComap_transport (E : Type*) (F : LocallyConstant ↥(pullback v f : Scheme.{u}) E)
    (H : ∃ F', lcComap E (mapPB p kK kB l hl) F' =
      lcComap E (isPullback_transport hK c hc).isoPullback.hom F) :
    ∃ F', lcComap E (mapPB v f π h hh) F' = F := by
  obtain ⟨F', hF'⟩ := H
  refine ⟨lcComap E (isPullback_transport hB c hc).isoPullback.inv F', ?_⟩
  have e1 : ∀ {S₁ S₂ : Scheme.{u}} (e : S₁ ≅ S₂) (G : LocallyConstant S₁ E),
      lcComap E e.hom (lcComap E e.inv G) = G := fun e G ↦ by
    rw [← HenselPair.lcComap_comp, Iso.hom_inv_id, HenselPair.lcComap_id]
  have e2 : ∀ {S₁ S₂ : Scheme.{u}} (e : S₁ ≅ S₂) (G : LocallyConstant S₂ E),
      lcComap E e.inv (lcComap E e.hom G) = G := fun e G ↦ by
    rw [← HenselPair.lcComap_comp, Iso.inv_hom_id, HenselPair.lcComap_id]
  rw [lcComap_transport hh hK hB hl hjl c hc, e1, hF', e2]

end Transport

end WeilConjectures.Etale.EmbedGlobal

namespace WeilConjectures.Etale.EmbedGlobal

open HenselPair (specAlg lcComap)
open WeilConjectures.Etale.Embed (mapPB specAlg_comp_specAlg)

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

section Chart

variable {X X' : Scheme.{u}} (f : X' ⟶ X) [QuasiCompact f] [QuasiSeparated f]
  {W : X.Opens} (hW : IsAffineOpen W) (hW' : IsAffineOpen (f ⁻¹ᵁ W))
  {Vs : Scheme.{u}} (v : Vs ⟶ X) [hV : IsAffine Vs] [hv : AlgebraicGeometry.Etale v]
  (hVW : ⊤ ≤ v ⁻¹ᵁ W)

omit [QuasiCompact f] [QuasiSeparated f] in
include hW hv in
lemma etale_appLE : (v.appLE W ⊤ hVW).hom.Etale :=
  HasRingHomProperty.appLE (P := @AlgebraicGeometry.Etale) v inferInstance ⟨W, hW⟩
    ⟨⊤, isAffineOpen_top _⟩ hVW

omit [QuasiCompact f] [QuasiSeparated f] in
omit hv in
include hV in
lemma isoSpec_inv_hom_eq :
    letI := (v.appLE W ⊤ hVW).hom.toAlgebra
    Vs.isoSpec.symm.hom ≫ v = specAlg Γ(X, W) Γ(Vs, ⊤) ≫ hW.fromSpec := by
  have := IsAffineOpen.SpecMap_appLE_fromSpec v hW (isAffineOpen_top Vs) hVW
  rw [IsAffineOpen.fromSpec_top] at this
  exact this.symm

end Chart

end WeilConjectures.Etale.EmbedGlobal


