-- Prove2me | Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
-- name    : Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T11:20:55.773041+00:00
-- url     : https://prove2.me/theorems/d57f3314-d5b7-5eb9-854b-ef54b010c7e9
-- title:
--   Period Lattice Finitely Generated
-- statement:
--   Definitions and structural lemmas for Period Lattice Finitely Generated, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/PeriodLatticeFinitelyGenerated.lean

import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_75.hex_7d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_IsAdmissibleFlagPairOfUnitriangularLeftAutomorph
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_81.hex_ec.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_LinkThetaStatementFamily
import Definitions.hex_ee.hex_32.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_DualWeylPoint
import Definitions.hex_79.hex_7f.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_TensorBasis
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective
import Theorems.hex_e9.hex_b3.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_PLat_proj
import Theorems.hex_32.hex_b5.Thm_P2M_Formalism_BasicNotions_Examples__CD_Chart_injOn_8b27bc3b6990

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
namespace Formalism.L2.Ker
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Th1.H
section Num
variable {S : Finset ℕ}
end Num
section Gen
variable {V : Type} [AddCommGroup V] [Module ℂ V] {S : Finset ℕ}
end Gen
section Tw
open Formalism.HermitianLatticesTheory Formalism.L2.Col
variable {E : Type} [Field E] [NumberField E] [StarRing E]
variable {W : Type} [AddCommGroup W] [Module E W] [Module (𝓞 E) W] [IsScalarTower (𝓞 E) E W]
end Tw
section Read
open Formalism.L2.Col
variable {D : D7} {X : Fields} (s : Seam D X) {a b : ℕ}
end Read
section Wt
open MvPolynomial Formalism.L2.DIV
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {a b n : ℕ}
def liftL (φ : Pol K ι b →ₐ[K] Pol K ι b) :
    MvPolynomial ((ι × Fin b × Fin b) ⊕ DVar ι a b) K →ₐ[K] MvPolynomial ((ι × Fin b × Fin b) ⊕ DVar ι a b) K :=
  aeval (Sum.elim (fun v => rename Sum.inl (φ (X v))) fun w => X (Sum.inr w))
def resB (h : a ≤ b) (β : ι → Matrix (Fin b) (Fin b) K) : ι → Matrix (Fin a) (Fin a) K :=
  fun τ r s => β τ (Fin.castLE h r) (Fin.castLE h s)
end Wt
section BaseCh
open MvPolynomial Formalism.L2.DIV
variable {K L : Type} [Field K] [Field L] {ι : Type} [Fintype ι] {a b : ℕ}
end BaseCh
section UnfG
open MvPolynomial Formalism.L2.DIV
variable {ι : Type} [Fintype ι] {a b : ℕ} {Y Y' : Type}
end UnfG
section VVWt
open MvPolynomial Formalism.L2.DIV Formalism.GradedWeylDivisibility
variable {K : Type} [Field K] {r n : ℕ}
def colSub1 (β : Matrix (Fin n) (Fin n) K) : MvPolynomial (Fin r × Fin n) K →ₐ[K] MvPolynomial (Fin r × Fin n) K :=
  aeval fun v => ∑ w : Fin n, C (β w v.2) * X (v.1, w)
def colSc (t : Fin n) (d : K) : MvPolynomial (Fin r × Fin n) K →ₐ[K] MvPolynomial (Fin r × Fin n) K :=
  aeval fun v => C (if v.2 = t then d else 1) * X v
def colAddS (t : Fin n) (S : Finset (Fin n)) (c : Fin n → K) : MvPolynomial (Fin r × Fin n) K →ₐ[K] MvPolynomial (Fin r × Fin n) K :=
  aeval fun v => if v.2 = t then X v + ∑ l ∈ S, C (c l) * X (v.1, l) else X v
def colOne (β : Matrix (Fin n) (Fin n) K) (t : Fin n) : MvPolynomial (Fin r × Fin n) K →ₐ[K] MvPolynomial (Fin r × Fin n) K :=
  aeval fun v => if v.2 = t then ∑ w : Fin n, C (β w t) * X (v.1, w) else X v
open Classical in

def cutCol (β : Matrix (Fin n) (Fin n) K) (t : Fin n) : Matrix (Fin n) (Fin n) K :=
  fun w s => if s = t then (if w = t then 1 else 0) else β w s
variable {ι : Type} [Fintype ι]
end VVWt
section WtVVA
open MvPolynomial Formalism.L2.DIV Formalism.GradedWeylDivisibility
variable {K : Type} [Field K] {r n : ℕ}
end WtVVA
section WtVVB
open MvPolynomial Formalism.L2.DIV Formalism.GradedWeylDivisibility
variable {K : Type} [Field K] {n : ℕ} {ι : Type}
abbrev Off (ι : Type) (n : ℕ) (τ : ι) : Type := {v : ι × Fin n × Fin n // v.1 ≠ τ}
open Classical in

def psi (τ : ι) : Pol K ι n →ₐ[K] MvPolynomial (Off ι n τ) (MvPolynomial (Fin n × Fin n) K) :=
  aeval fun v => if h : v.1 = τ then C (X v.2) else X ⟨v, h⟩
def psi' (τ : ι) : MvPolynomial (Off ι n τ) (MvPolynomial (Fin n × Fin n) K) →+* Pol K ι n :=
  eval₂Hom (blockEmb K τ).toRingHom fun w => X w.1
def gOf (τ : ι) (m : ι × Fin n × Fin n →₀ ℕ) : Fin n × Fin n →₀ ℕ := m.comapDomain (Prod.mk τ) (Prod.mk_right_injective τ).injOn
def rOf (τ : ι) (m : ι × Fin n × Fin n →₀ ℕ) : Off ι n τ →₀ ℕ := m.comapDomain Subtype.val Subtype.val_injective.injOn
def atPos (τ : ι) (π : MvPolynomial (Fin n × Fin n) K →ₗ[K] MvPolynomial (Fin n × Fin n) K) : Pol K ι n →ₗ[K] Pol K ι n :=
  (basisMonomials _ K).constr K fun m => psi' τ (monomial (rOf τ m) (π (monomial (gOf τ m) 1)))
def TS [Fintype ι] (W : ι → Submodule K (MvPolynomial (Fin n × Fin n) K)) (S : Finset ι) : Submodule K (Pol K ι n) :=
  Submodule.span K {P | ∃ F : ι → MvPolynomial (Fin n × Fin n) K, (∀ σ ∈ S, F σ ∈ W σ) ∧ P = ∏ σ, blockEmb K σ (F σ)}
end WtVVB
section Unf
open MvPolynomial
end Unf
section Comb
end Comb
section Ent
end Ent
section Tests
variable {D : D7} {u : D.what₂.Word} {C : ColumnChain D.R D.what₂.Tau (D.hcW u)}
end Tests
section Cons
end Cons
section Tests2
variable {D : D7} {u : D.what₂.Word} {C : ColumnChain D.R D.what₂.Tau (D.hcW u)}
end Tests2
section SeamLatS
open Formalism.L2.Col
variable {D : D7} {X : Fields} (s : Seam D X) {a b : ℕ}
def matOf (y : HomE X.E a b) : Matrix (Fin b) (Fin a) D.host.E := fun i j => s.iE (y (Pi.single j 1) i)
end SeamLatS
section Fin
variable {V : Type} [AddCommGroup V]
end Fin
section LamFGS
open Formalism.L2.Col Formalism.HermitianLatticesTheory
end LamFGS
section JetX
open MvPolynomial Formalism.L2.DIV
end JetX
namespace Test
open MvPolynomial Formalism.L2.DIV
abbrev Fr (n : ℕ) : Type := {f : Unit → Matrix (Fin n) (Fin n) ℂ // ∀ τ, (f τ).det ≠ 0}
def frV (n : ℕ) : Fr n → Unit → Matrix (Fin n) (Fin n) ℂ := Subtype.val
def nu10 : Unit → Fin 2 → ℕ := fun _ r => if r = 0 then 1 else 0
def firstFrameCoordinate : Pol ℂ Unit 2 := X ((), 0, 0)
def Th1 : VCx Unit 2 3 → ℂ := fun z => 1 + z () 0 0
def complementLatticeOfDatum : VCx Unit 2 3 →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0).comp
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => Fin 2 → ℂ) 0).comp
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Unit => Fin 3 → Fin 2 → ℂ) ()))
end Test
namespace Test
def x3 : ℂ := ⟨1 / 3, 0⟩
def y3 : ℂ := ⟨0, 1 / 3⟩
end Test
end Formalism.L2.Ker


