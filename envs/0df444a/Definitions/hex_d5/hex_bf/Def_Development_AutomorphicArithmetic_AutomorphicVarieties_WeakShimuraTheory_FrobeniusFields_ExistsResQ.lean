-- Prove2me | Definitions.hex_d5.hex_bf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_FrobeniusFields_ExistsResQ
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_FrobeniusFields_ExistsResQ
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T12:20:43.205163+00:00
-- url     : https://prove2.me/theorems/d5bf3d5e-3e5a-5779-97ab-3ee1314bcb33
-- title:
--   Exists Res Q
-- statement:
--   Definitions and structural lemmas for Exists Res Q, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/FrobeniusFields/ExistsResQ.lean

import Definitions.hex_6b.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_NearSplit
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement
namespace UpperTheory.V.Ws
variable {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l}
structure QuadAt (p : ℕ) (s : ℤˣ) (S : Finset ℕ) (η : G ℚ Ω →* ℤˣ) : Prop where
  prime : p.Prime
  nm : p ∉ S
  opn : IsOpen (η.ker : Set (G ℚ Ω))
  idx : η.ker.index = 2
  unr : ∀ A : ValuationSubring Ω, ¬ A.valuation (p : Ω) < 1 → Ine (F := ℚ) A ≤ η.ker
  ram : ∀ A : ValuationSubring Ω, A.valuation (p : Ω) < 1 → ∃ g ∈ Ine (F := ℚ) A, η g = -1
  cc : ∀ σ : G ℚ Ω, IsCC σ → η σ = s
  split : ∀ q ∈ S, ∀ A : ValuationSubring Ω, A.valuation (q : Ω) < 1 → Dec (F := ℚ) A ≤ η.ker
structure Kap (D : Raw Ω c) (κ : G ℚ Ω →* c.Oˣ) : Prop where
  opn : IsOpen (κ.ker : Set (G ℚ Ω))
  pow : ∃ j : ℕ, κ ^ l ^ j = 1
  unrS : ∀ A, Raw.Away D.S A → Ine (F := ℚ) A ≤ κ.ker
  unrL : ∀ A : ValuationSubring Ω, A.valuation (l : Ω) < 1 → Ine (F := ℚ) A ≤ κ.ker
  kb : ∀ A, Raw.Away {l} A → ∀ g ∈ Ine (F := ℚ) A, Raw.bar D.Psi g = 1 → κ g = 1 → D.ψ g = 1
  kc : ∃ m : ℕ, l.Coprime m ∧ ∀ g, cycZ ℚ Ω l g = 1 → κ g = 1 → D.ψ g ^ m = 1
structure Set2 (D : Raw Ω c) where
  κ : G ℚ Ω →* c.Oˣ
  p₃ : ℕ
  p : ℕ
  p' : ℕ
  φ : G ℚ Ω →* ℤˣ
  η : G ℚ Ω →* ℤˣ
  η' : G ℚ Ω →* ℤˣ
  kap : Kap D κ
  hφ : QuadAt p₃ 1 D.S φ
  hη : QuadAt p (-1) (insert p₃ D.S) η
  hη' : QuadAt p' (-1) (insert p (insert p₃ D.S)) η'
  psi_cc : ∀ σ : G ℚ Ω, IsCC σ → D.Psi σ = 1
  ord : ∃ n : ℕ, D.ξ ^ 2 ^ n = 1
  xi : ∀ A, Raw.Away {2} A → Ine (F := ℚ) A ≤ D.ξ.ker
  ev : ∃ t, D.om t = 1 ∧ κ t = 1 ∧ Raw.bar D.Psi t = -1
  bigL : ∀ A : ValuationSubring Ω, A.valuation (l : Ω) < 1 →
    ∃ g ∈ Dec (F := ℚ) A, Raw.bar D.Psi g = 1 ∧ κ g = 1 ∧ Raw.bar D.ξ g ^ 4 ≠ 1
  big2 : ∀ A : ValuationSubring Ω, A.valuation (2 : Ω) < 1 →
    ∃ g ∈ Ine (F := ℚ) A, Raw.bar D.Psi g = 1 ∧ κ g = 1 ∧ Raw.bar D.ξ g ^ 4 ≠ 1
namespace Set2
variable {D : Raw Ω c} (X : Set2 D)
def H : Subgroup (G ℚ Ω) :=
  ((Units.map (residue c.O).toMonoidHom).comp D.Psi).eqLocus
    ((Units.map (Int.castRingHom (ResidueField c.O)).toMonoidHom).comp X.φ) ⊓ X.η.eqLocus X.η' ⊓ X.κ.ker
structure Elts (a u t : G ℚ Ω) : Prop where
  a_mem : a ∈ X.H ⊓ X.η.ker
  a_xi : Raw.bar D.ξ a = -1
  a_psi : Raw.bar D.Psi a = 1
  a_om : Raw.bar D.om a = -1
  u_mem : u ∈ X.H ⊓ X.η.ker
  u_xi : Raw.bar D.ξ u ^ 4 ≠ 1
  u_psi : Raw.bar D.Psi u = 1
  u_om : D.om u = 1
  t_mem : t ∈ X.H ⊓ X.η.ker
  t_xi : Raw.bar D.ξ t ^ 2 ≠ 1
  t_psi : Raw.bar D.Psi t = -1
  t_om : D.om t = 1
def On (T : Tower D) : Prop := T.F.fixingSubgroup = X.H ∧ T.K.fixingSubgroup = X.η.ker
end Set2
end UpperTheory.V.Ws
end


