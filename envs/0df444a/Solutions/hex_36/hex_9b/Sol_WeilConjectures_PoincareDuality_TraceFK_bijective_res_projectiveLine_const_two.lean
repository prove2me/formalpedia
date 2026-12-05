-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.bijective_res_projectiveLine_const_two
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:00:54.815025+00:00
-- url     : https://prove2.me/submissions/d54df881-4373-43f7-89ff-e651cbdc3a20

import Mathlib
import Definitions.hex_19.hex_c2.Def_WeilConjectures_PoincareDuality_TraceFKProjectiveLineConstFieldChangeHeavy
import Theorems.hex_a2.hex_4c.Thm_WeilConjectures_PoincareDuality_TraceFK_projectiveLineKummer_fibre

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.bijective_res_projectiveLine_const_two`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.GabberAffine
open WeilConjectures.ProjLine
open WeilConjectures.HigherDirectImage.Curve

namespace WeilConjectures.PoincareDuality.TraceFK

private def lineExtEquiv {K : Type} [Field K] [IsAlgClosed K]
    (m : ℕ) [NeZero m] (hm : (m : K) ≠ 0)
    {F : SmallEtaleAbelianSheaf (P1 K)} (i : F ≅ mu (P1 K) m) :
    Ext (freeSheaf (smallEtaleSiteTopology (P1 K)) (topEtale (P1 K))) F 2 ≃+ ZMod m :=
  (extPrecompIso (freeSheafTerminalIso _ (termIsTerminal (P1 K))).symm F 2).trans
    ((hIso i 2).trans (H2muEquivZMod (P1.π K) m hm))

set_option backward.isDefEq.respectTransparency.types false in

/-- H² of the projective line is invariant under field extension -/
theorem _root_.solution {K L : Type} [Field K] [Field L]
    [IsAlgClosed K] [IsAlgClosed L] {ρ : K →+* L} {g : P1 L ⟶ P1 K}
    (hP : IsPullback g (P1.π L) (P1.π K) (Spec.map (CommRingCat.ofHom ρ)))
    (m : ℕ) [NeZero m] (hm : (m : K) ≠ 0)
    {ζ : K} (hζ : IsPrimitiveRoot ζ m) :
    Function.Bijective (res g (constZN (P1 K) m) 2) := by
  classical
  have hn : (m : L) ≠ 0 := by simpa using ((map_ne_zero ρ).2 hm)
  have hζu (k : ℕ) (hk : 0 < k) (hkm : k < m) : IsUnit (ζ ^ k - 1) :=
    isUnit_iff_ne_zero.2 (sub_ne_zero.2 (fun h ↦
      (Nat.not_dvd_of_pos_of_lt hk hkm) (hζ.dvd_of_pow_eq_one k h)))
  let ζ' := isPrimitiveRoot_map m hζ.pow_eq_one hζu ρ
  let eK := lineExtEquiv m hm (constIsoMu (P1.π K) m hζ)
  let eL := lineExtEquiv m hn (constIso g (ZN.{0} m) ≪≫ constIsoMu (P1.π L) m ζ')
  let c := projectiveLineKummerClass K m hζ.pow_eq_one hζu (isUnit_natCast (P1.π K) m hm)
  let r := res g (constZN (P1 K) m) 2
  have hc : eL (r c) = -1 := by
    change H2muEquivZMod (P1.π L) m hn
      (Sheaf.H.map ((constIso g (ZN.{0} m)).hom ≫ phi (P1.π L) m ζ') 2
        ((Ext.mk₀ (freeSheafTerminalIso _ (termIsTerminal (P1 L))).inv).comp (r c) (zero_add 2))) = -1
    rw [Sheaf.H.map_apply, Ext.comp_assoc_of_third_deg_zero]
    exact projectiveLineKummer_fibre hP m hζ.pow_eq_one hζu (isUnit_natCast (P1.π K) m hm) hn
  have := Fintype.ofEquiv (ZMod m) eK.toEquiv.symm
  have := Fintype.ofEquiv (ZMod m) eL.toEquiv.symm
  apply (Fintype.bijective_iff_surjective_and_card _).2
  refine ⟨?_, (Fintype.card_congr eK.toEquiv).trans (Fintype.card_congr eL.toEquiv).symm⟩
  intro x
  obtain ⟨n, hn⟩ := ZMod.intCast_surjective (-(eL x))
  refine ⟨n • c, eL.injective ?_⟩
  change eL (r (n • c)) = eL x
  rw [map_zsmul, map_zsmul, hc, zsmul_neg, zsmul_one, hn, neg_neg]

end WeilConjectures.PoincareDuality.TraceFK
end

end
