-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.OpenDivisors.curve_kummer_one
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T03:25:47.113663+00:00
-- url     : https://prove2.me/submissions/28a40aba-716e-4d3a-9ebf-b06209a99172

import Mathlib
import Definitions.hex_96.hex_09.Def_WeilConjectures_PoincareDuality_CurveDualityCurveKummer
import Definitions.hex_06.hex_d0.Def_WeilConjectures_Etale_CurveGmHeavy2
import Definitions.hex_70.hex_91.Def_WeilConjectures_Etale_GenericLerayHeavy
import Theorems.hex_82.hex_f3.Thm_WeilConjectures_PoincareDuality_KummerRows_kummerH1_equiv

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.OpenDivisors.curve_kummer_one`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open private WeilConjectures.PoincareDuality.OpenDivisors.globalUnitEquiv from Definitions.hex_96.hex_09.Def_WeilConjectures_PoincareDuality_CurveDualityCurveKummer

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry Opposite FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality.KummerRows

namespace WeilConjectures.PoincareDuality.OpenDivisors
open private globalUnitEquiv from Definitions.hex_96.hex_09.Def_WeilConjectures_PoincareDuality_CurveDualityCurveKummer

set_option backward.isDefEq.respectTransparency.types false

variable {K : Type} [Field K] [IsAlgClosed K] {X : Scheme.{0}} [IsIntegral X] [CompactSpace X]
  (c : X ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 c]

private theorem mono_scalar_Dq (n : ℕ) [NeZero n] : Mono (scalar n (Dq c)) := by
  apply mono_of_injective
  intro V a b h
  have happ (x : ToType ((Dq c).obj.obj (op V))) :
      (scalar n (Dq c)).hom.app (op V) x = n • x := by
    rw [scalar, LambdaInj.nsmul_app]
    rfl
  rw [happ, happ] at h
  let v : ToType ((Dq c).obj.obj (op V)) →+ ((etalePt (kPts c)).obj V → ℤ) :=
    AddMonoidHom.mk' Cech.val Cech.val_add
  apply Cech.val_injective
  have he := congrArg (fun x => v x) h
  rw [map_nsmul, map_nsmul] at he
  funext t
  exact nsmul_right_injective (NeZero.ne n) (congrFun he t)

private theorem mod_map_congr {A B A' B' : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup A'] [AddCommGroup B']
    (n : ℕ) (e : A ≃+ A') (d : B ≃+ B') (f : A →+ B) (g : A' →+ B')
    (h : ∀ x, d (f x) = g (e x)) :
    Nonempty ((mapMod n f).ker ≃+ (mapMod n g).ker) := by
  let E := modEquiv n e
  let D := modEquiv n d
  have hm (x : Mod A n) : D (mapMod n f x) = mapMod n g (E x) := by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
    change reduce _ n (d (f a)) = reduce _ n (g (e a))
    rw [h]
  refine ⟨AddEquiv.ofBijective
    ((E.toAddMonoidHom.comp (mapMod n f).ker.subtype).codRestrict _ ?_) ?_⟩
  · intro x
    change mapMod n g (E x.val) = 0
    rw [← hm, x.property, map_zero]
  · constructor
    · intro a b hab
      exact Subtype.ext (E.injective (congrArg Subtype.val hab))
    · intro b
      refine ⟨⟨E.symm b.val, ?_⟩, Subtype.ext (E.apply_symm_apply b.val)⟩
      change mapMod n f (E.symm b.val) = 0
      apply D.injective
      rw [hm, E.apply_symm_apply, b.property, map_zero]

/-- H¹ of a curve by the Kummer sequence -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : K) ≠ 0) (ν : ℕ) :
    Nonempty (Hfin ℓ X ν 1 ≃+ (mapMod (ℓ ^ (ν + 1)) (unitDivHom c)).ker) := by
  let n := ℓ ^ (ν + 1)
  haveI : NeZero n := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
  have hn : (n : K) ≠ 0 := by dsimp [n]; rw [Nat.cast_pow]; exact pow_ne_zero _ hℓ
  haveI : NeZero (n : K) := ⟨hn⟩
  obtain ⟨A, hA⟩ := exists_finiteDimensional_ratFunc c
  letI := A
  letI := hA
  haveI : Mono (scalar n (Dq c)) := mono_scalar_Dq c n
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K n
  obtain ⟨eK⟩ := kummerH1_equiv (divSeq c) n (divSeq_shortExact c)
    (kernel.ι _) (kernel.condition _) (Kummer.shortExact n (isUnit_natCast c n hn))
    (H_pushforward_Gm_subsingleton c 0)
  obtain ⟨eD⟩ := mod_map_congr n
    ((Sheaf.H.equiv₀ (Gpush X) (termIsTerminal X)).trans (globalUnitEquiv c).symm)
    ((Sheaf.H.equiv₀ (Dq c) (termIsTerminal X)).trans (globalDivEquiv c))
    (Sheaf.H.map (divMap c) 0) (unitDivHom c) (by
      intro x
      change globalDivEquiv c (Sheaf.H.equiv₀ (Dq c) (termIsTerminal X)
          (Sheaf.H.map (divMap c) 0 x)) =
        globalDivEquiv c ((divMap c).hom.app (op (termObj X))
          (globalUnitEquiv c ((globalUnitEquiv c).symm
            (Sheaf.H.equiv₀ (Gpush X) (termIsTerminal X) x))))
      rw [AddEquiv.apply_symm_apply, Sheaf.H.equiv₀_naturality])
  exact ⟨(hIso (constIsoMu c n hζ) 1).trans (eK.trans eD)⟩

end WeilConjectures.PoincareDuality.OpenDivisors
end

end
