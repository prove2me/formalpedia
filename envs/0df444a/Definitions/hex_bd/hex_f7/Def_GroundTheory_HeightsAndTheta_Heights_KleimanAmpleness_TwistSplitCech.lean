-- Prove2me | Definitions.hex_bd.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistSplitCech
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistSplitCech
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T08:36:22.59987+00:00
-- url     : https://prove2.me/theorems/bdf771f0-9ac3-4eaf-87e7-7fd1bf5a92af
-- title:
--   Twist Split Cech
-- statement:
--   Definitions and structural lemmas for Twist Split Cech, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/TwistSplitCech.lean

import Mathlib
import Definitions.hex_4b.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistSplitLoc
import Theorems.hex_df.hex_5d.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_exists_locEmb_eq_6cc96fc5108f
import Theorems.hex_cc.hex_78.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_locGood_locEmb_5c06402c1335
import Theorems.hex_c2.hex_09.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_twLocPart_le_twistSub_212efbe37907
import Theorems.hex_c3.hex_89.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_twistSub_le_twLocPart_4309e71487a8

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial Pointwise AddMonoidAlgebra
noncomputable section
universe u w
section Split
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ}
  {x : Fin (N + 1) → Ω} {r : ℕ}
theorem UT.toL_add {η : Fin (r + 1) → Ω} (v v' : UT x η) : UT.toL (v + v') = UT.toL v + UT.toL v' := rfl
theorem UT.toL_zero {η : Fin (r + 1) → Ω} : UT.toL (0 : UT x η) = 0 := rfl
def upI {i : ℕ} (K : Cech.Idx (support x) i) : Cech.Idx (Finset.univ : Finset (Fin (N + 1))) i :=
  ⟨⟨K.1.1, K.1.2.1, Finset.subset_univ _⟩, K.2⟩
def downI {i : ℕ} (J : Cech.Idx (Finset.univ : Finset (Fin (N + 1))) i) (h : J.1.1 ⊆ support x) :
    Cech.Idx (support x) i :=
  ⟨⟨J.1.1, J.1.2.1, h⟩, J.2⟩
variable (η : Fin (r + 1) → Ω) (M₀ : FinGradedSub (S := S) (x := x) Ω) (n : ℕ) (c : ℤ)
def cf (I : Finset (Fin (N + 1))) (hI : I ⊆ support x) :
    LocMod (MvPolynomial (Fin (r + 1)) S) N (TwM η M₀) I →+ Ω where
  toFun w := (UT.toL (locEmb η M₀ I hI w)).coeff ((n : ℤ), c)
  map_zero' := by rw [map_zero, UT.toL_zero, AddMonoidAlgebra.coeff_zero]; rfl
  map_add' w w' := by
    rw [map_add, UT.toL_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
variable {G B : SubSystem S x Ω} (hG : ∀ I, M₀.tilde 0 I = G.sub I)
  (hB : ∀ I, Submodule.span (chartRing S x I) (Set.range η) = B.sub I)
def ιfun (K : Chart x) (z : ((G.twist (B.pow n)).twist (twistSys S x c)).sub K) :
    LocMod (MvPolynomial (Fin (r + 1)) S) N (TwM η M₀) K.1 :=
  (exists_locEmb_eq η M₀ ⟨K.1, K.2.1, Finset.subset_univ _⟩ K.2.2
    (twistSub_le_twLocPart η M₀ hG hB K n c z.2)).choose
open Classical in

def Fmap (i : ℕ) (t : Cech.Cochain (fun K : Chart x => ↥(((G.twist (B.pow n)).twist (twistSys S x c)).sub K)) i) :
    Cech.Cochain (locSys (MvPolynomial (Fin (r + 1)) S) N (TwM η M₀)) i :=
  fun J => if h : J.1.1 ⊆ support x then ιfun η M₀ n c hG hB (downI J h).1 (t (downI J h)) else 0
def gm (i : ℕ) (s : Cech.Cochain (locSys (MvPolynomial (Fin (r + 1)) S) N (TwM η M₀)) i)
    (K : Cech.Idx (support x) i) : Ω :=
  cf η M₀ n c (upI K).1.1 K.1.2.2 (s (upI K))
include hG hB in
theorem gm_mem (i : ℕ) {s : Cech.Cochain (locSys (MvPolynomial (Fin (r + 1)) S) N (TwM η M₀)) i}
    (hs : s ∈ Cech.Cdeg (locSys (MvPolynomial (Fin (r + 1)) S) N (TwM η M₀)) (degLoc (twGraded η M₀) c) i)
    (K : Cech.Idx (support x) i) : gm η M₀ n c i s K ∈ ((G.twist (B.pow n)).twist (twistSys S x c)).sub K.1 := by
  rw [Cech.Cdeg, Submodule.mem_pi] at hs
  exact twLocPart_le_twistSub η M₀ hG hB K.1 n c
    (locGood_locEmb η M₀ (upI K).1 K.1.2.2 (hs (upI K) (Set.mem_univ _)) n)
def Gm (i : ℕ) (s : Cech.Cochain (locSys (MvPolynomial (Fin (r + 1)) S) N (TwM η M₀)) i)
    (hs : s ∈ Cech.Cdeg (locSys (MvPolynomial (Fin (r + 1)) S) N (TwM η M₀)) (degLoc (twGraded η M₀) c) i) :
    Cech.Cochain (fun K : Chart x => ↥(((G.twist (B.pow n)).twist (twistSys S x c)).sub K)) i :=
  fun K => ⟨gm η M₀ n c i s K, gm_mem η M₀ n c hG hB i hs K⟩
end Split
end
end GroundTheory.Heights₂.Heights.Kleiman


