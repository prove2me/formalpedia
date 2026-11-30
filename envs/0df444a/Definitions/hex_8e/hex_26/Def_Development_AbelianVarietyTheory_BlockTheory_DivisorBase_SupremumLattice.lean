-- Prove2me | Definitions.hex_8e.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SupremumLattice
-- name    : Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SupremumLattice
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T11:33:49.387077+00:00
-- url     : https://prove2.me/theorems/8e26d8b8-0ee0-47b8-b941-a6da99de7e9e
-- title:
--   Supremum Lattice
-- statement:
--   Definitions and structural lemmas for Supremum Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/SupremumLattice.lean

import Mathlib
import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_6c.hex_b2.Def_Formalism_SharpRestriction_Divisibility_AbelianOpenPart_KaSmallNonpos
import Theorems.hex_e5.hex_a9.Thm_Formalism_L2_Pj_isVal_valSet

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.SupremumLattice
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
section Ambient
variable {K : Type} [Field K] [NumberField K] {R : Type} [CommRing R] [Algebra K R] [Algebra (𝓞 K) R]
  [IsScalarTower (𝓞 K) K R] (C : Submodule K R) (Vs : HeightOneSpectrum (𝓞 K) → Set (R → EReal))
  (hV : ∀ la, ∀ v ∈ Vs la, IsVal la v)
def supIn : Submodule (𝓞 K) R := (latOf C Vs hV).map (C.subtype.restrictScalars (𝓞 K))
end Ambient
variable {D : D7}
def supLattice (T : Core D) (j : ℕ) (a : (D.host.E →+* ℂ) × ℕ → ℕ) (n : ℕ) : Submodule (𝓞 T.Q.c.F) (T.R j) :=
  supIn (T.cuspA j a n) (valSet (T.Q.Xo j) T.Q.c (algCls (T.Q.Xo j) T.Q.c)) fun la => isVal_valSet la
def SupLatticeFullAt (T : Core D) (j : ℕ) (a : (D.host.E →+* ℂ) × ℕ → ℕ) (n : ℕ) : Prop :=
  (supLattice T j a n).FG ∧ Submodule.span T.Q.c.F (supLattice T j a n : Set (T.R j)) = T.cuspA j a n
def kappaExp (D : D7) (hK : DV.KapDef D) (hn : Even D.R.nV) (j : ℕ) : (D.host.E →+* ℂ) × ℕ → ℕ :=
  wtA (DIV.Cons.kaWt D hK hn j)
def IntegralCuspFormsFullLattice : Prop :=
  ∀ (D : D7) (hK : DV.KapDef D) (hn : Even D.R.nV) (T : Core D), LawsM T → ∀ j, InR D j →
    SupLatticeFullAt T j (kappaExp D hK hn j) D.R.nV
example (T : Core D) (h : LawsM T) (j : ℕ) (hj : InR D j) (la : HeightOneSpectrum (𝓞 T.Q.c.F)) :
    Nonempty (T.PtM j la) := by
  obtain ⟨V, io, e, ho, y, hy⟩ := h.ptNe j hj la
  exact ⟨⟨_, PtV.mk la ho y hy () trivial, rfl⟩⟩
end GlobalTheory.IndefiniteRowSideFullHecke.SupremumLattice


