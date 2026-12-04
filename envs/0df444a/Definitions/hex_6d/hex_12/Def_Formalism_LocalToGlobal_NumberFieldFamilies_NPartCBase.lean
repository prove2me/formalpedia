-- Prove2me | Definitions.hex_6d.hex_12.Def_Formalism_LocalToGlobal_NumberFieldFamilies_NPartCBase
-- name    : Formalism_LocalToGlobal_NumberFieldFamilies_NPartCBase
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T21:31:27.878544+00:00
-- url     : https://prove2.me/theorems/6d129da9-ab3e-5944-a0bc-05df3c3eb1f7
-- title:
--   NPart CBase
-- statement:
--   Definitions and structural lemmas for NPart CBase, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/NPartCBase.lean

import Definitions.hex_ea.hex_ff.Def_Formalism_LocalToGlobal_NumberFieldFamilies_NPartCNd
import Definitions.hex_b9.hex_7f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedHecke
import Definitions.hex_09.hex_b7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocI
import Definitions.hex_4a.hex_16.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_IsLocalRingOfComplete
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP NumberField IsDedekindDomain Formalism.BasicNotions.Loc TensorProduct
namespace Formalism.L2.Fam.NPC.BaseC
variable {R : Ranks} (H : Host R) (what₂ : Rows.Data R)
instance factRes (w : what₂.places.Pl) : Fact (what₂.places.resChar w).Prime := ⟨what₂.places.resChar_prime w⟩
structure PlEmb where
  emb : ∀ w : what₂.places.Pl, what₂.LL →+* PadicAlgCl (what₂.places.resChar w)
  emb_w : ∀ w (x : what₂.LL), 0 ≤ what₂.places.val w x ↔ ‖emb w x‖ ≤ 1
structure CoefIn where
  E : PlEmb what₂
  Kx : ∀ (_j : ℕ) (w : what₂.places.Pl), FinExt (what₂.places.resChar w)
  hKx : ∀ j w (x : what₂.LL), E.emb w x ∈ (Kx j w).1
variable {what₂} (X : CoefIn what₂)
def OcC (j : ℕ) (w : what₂.places.Pl) : Type := ↥(OL (X.Kx j w))
instance (j w) : CommRing (OcC X j w) := inferInstanceAs (CommRing ↥(OL (X.Kx j w)))
instance (j w) : IsDomain (OcC X j w) := inferInstanceAs (IsDomain ↥(OL (X.Kx j w)))
instance (j w) : IsDiscreteValuationRing (OcC X j w) := inferInstanceAs (IsDiscreteValuationRing ↥(OL (X.Kx j w)))
instance (j w) : Algebra ℤ_[what₂.places.resChar w] (OcC X j w) := inferInstanceAs (Algebra ℤ_[what₂.places.resChar w] ↥(OL (X.Kx j w)))
instance (j w) : Module.Finite ℤ_[what₂.places.resChar w] (OcC X j w) :=
  inferInstanceAs (Module.Finite ℤ_[what₂.places.resChar w] ↥(OL (X.Kx j w)))
instance (j w) : TopologicalSpace (OcC X j w) := inferInstanceAs (TopologicalSpace ↥(OL (X.Kx j w)))
instance (j w) : IsTopologicalRing (OcC X j w) := inferInstanceAs (IsTopologicalRing ↥(OL (X.Kx j w)))
def ecC (j : ℕ) (w : what₂.places.Pl) : what₂.LL →+* FractionRing (OcC X j w) :=
  Formalism.BasicNotions.Examples₂.TwB.embF (X.Kx j w) (X.E.emb w) (X.hKx j w)
instance algLL (j : ℕ) (w : what₂.places.Pl) : Algebra what₂.LL (FractionRing (OcC X j w)) := (ecC X j w).toAlgebra
def VC (j : ℕ) (w : what₂.places.Pl) : Type := FractionRing (OcC X j w) ⊗[what₂.LL] what₂.MtL (what₂.muTw w) j
instance (j w) : AddCommGroup (VC X j w) := inferInstanceAs (AddCommGroup (FractionRing (OcC X j w) ⊗[what₂.LL] what₂.MtL (what₂.muTw w) j))
instance modK (j w) : Module (FractionRing (OcC X j w)) (VC X j w) :=
  inferInstanceAs (Module (FractionRing (OcC X j w)) (FractionRing (OcC X j w) ⊗[what₂.LL] what₂.MtL (what₂.muTw w) j))
instance modO (j w) : Module (OcC X j w) (VC X j w) := Module.compHom (VC X j w) (algebraMap (OcC X j w) (FractionRing (OcC X j w)))
instance towO (j w) : IsScalarTower (OcC X j w) (FractionRing (OcC X j w)) (VC X j w) where
  smul_assoc a k v := by
    change (a • k) • v = algebraMap (OcC X j w) (FractionRing (OcC X j w)) a • (k • v)
    rw [Algebra.smul_def, mul_smul]
def iVC (j : ℕ) (w : what₂.places.Pl) : what₂.MtL (what₂.muTw w) j →ₛₗ[ecC X j w] VC X j w where
  toFun x := (1 : FractionRing (OcC X j w)) ⊗ₜ[what₂.LL] x
  map_add' x y := TensorProduct.tmul_add _ _ _
  map_smul' c x := by
    change (1 : FractionRing (OcC X j w)) ⊗ₜ[what₂.LL] (c • x) = ecC X j w c • ((1 : FractionRing (OcC X j w)) ⊗ₜ[what₂.LL] x)
    rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one, smul_eq_mul, mul_one]
    rfl
end Formalism.L2.Fam.NPC.BaseC


