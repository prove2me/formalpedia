-- Prove2me | Definitions.hex_fd.hex_3b.Def_GRHReadableT013
-- name    : GRHReadableT013
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-09T21:20:26.907167+00:00
-- url     : https://prove2.me/theorems/fd3b2e4c-459d-51d1-be7d-af3d653ac205
-- title:
--   Definitions bundle GRHReadableT013 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 140 declarations of that development: 32 definitions, 1 inductive type or structure, 4 instances and 103 theorems. The definitions and types are `GRHReadable.New.Fock.blockMatrix`, `GRHReadable.New.Fock.blockU`, `GRHReadable.New.Fock.fockSpace`, `GRHReadable.New.Fock.heisenbergDeriv`, `GRHReadable.New.Fock.holomorphicCoord`, `GRHReadable.New.Fock.lowerOp`, `GRHReadable.New.Fock.piTensor`, `GRHReadable.New.Fock.polyVector`, `GRHReadable.New.Fock.posProj`, `GRHReadable.New.Fock.raiseOp`, `GRHReadable.New.Fock.realHeisenberg`, `GRHReadable.New.Fock.realHeisenbergOp`, `GRHReadable.New.Fock.realVac`, `GRHReadable.New.Fock.vacVector`, `GRHReadable.New.G.neg`, `GRHReadable.New.G.reindex`, `GRHReadable.New.G.sum`, `GRHReadable.New.Gf.componentOn`, `GRHReadable.New.HeckeChar.finPart`, `GRHReadable.New.IsProfiniteRing`, `GRHReadable.New.IsTameAtLevel`, `GRHReadable.New.IsTwistedRoot`, `GRHReadable.New.U.block`, `GRHReadable.New.U.blockSumOne`, `GRHReadable.New.U.reindex`, `GRHReadable.New.U.sum`, `GRHReadable.New.Weil.normNegOne`, `GRHReadable.New.blockGL`, `GRHReadable.New.normNegOneIdele`, `GRHReadable.New.ofSplitPlaces`, `GRHReadable.New.quotientNatMap`, `GRHReadable.New.reindexGL`, `GRHReadable.Set.conjClosure`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Adelic.Adeles.AdditiveCharacter`, `Lib.Adelic.Adeles.IdeleModulus`, `Lib.Adelic.Adeles.StrongApproximation`, `Lib.Adelic.Unitary.ComponentsAndBlockSums`, `Lib.Adelic.Witt.WittTheorem`, `Lib.ClassField.HeckeCharacter.Basic`, `Lib.GaloisRep.BaseChange.Defs`, `Lib.GaloisRep.Hilbert90.TameActions`, `Lib.GaloisRep.Hilbert90.UnitaryGroups`, `Lib.General.Groups.CongruenceSubgroups`, `Lib.General.LinearAlgebra.HermitianMatrices`, `Lib.General.LinearAlgebra.MatrixPolynomials`, `Lib.Weil.Fock.Basic`.
--
--   **Imports.** It imports the bundles `GRHReadableT005` and `GRHReadableT006` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT022`, `GRHReadableT023`, `GRHReadableT024`, `GRHReadableT025`, `GRHReadableT026`, `GRHReadableT027`, `GRHReadableT028` and `GRHReadableT031`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_7f.hex_8c.Def_GRHReadableT005
import Definitions.hex_35.hex_dd.Def_GRHReadableT006

section
-- module Solutions.GRHReadable.Lib.General.Groups.CongruenceSubgroups
attribute [-instance] _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instInvolutiveStarFinPlace _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instLocallyCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.G.adeleMatrix_snd _root_.GRHReadable.New.Gf.codRestrict_eq_mk _root_.GRHReadable.New.Gf.coe_inv _root_.GRHReadable.New.Gf.coe_mul _root_.GRHReadable.New.Gf.coe_mul_U _root_.GRHReadable.New.Gf.coe_one _root_.GRHReadable.New.Gf.subtype_eq_val _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.U.norm_det _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdSpace_embFin _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Integral, congruence and unitary matrix groups over a ring, with their topology

The file opens with a few general facts on induction, reindexing, compact, open and closed sets, and
integrability.

* `New.intGL`, `New.congruenceGL`: the matrices of `GL n R` that are invertible over a subring `O`,
  and the congruence subgroups among them; `New.intGL.toMatrix` reads such a matrix over `O`, and
  `New.intGL.map` applies a ring map out of `O`.
* `New.U`: the unitary group of a matrix `J`, the `g` in `GL n R` with `gᴴ * J * g = J`, with change
  of ring `New.U.map`, change of basis `New.U.conj` and determinant `New.U.det`.
* `New.U.isClosedEmbedding_coe`: for invertible `J`, `U J` is closed in the space of matrices; with
  the bound on the entries of a unitary matrix, this gives that the complex unitary group of the
  identity matrix is compact.

The file also supplies the Polish and Borel instances on units, the measurable and measure space
structures on matrices, the Polish instance on unitary groups and the Borel instance on complex
ones, local compactness of unitary groups, and the additive Haar measure on matrices.
-/

noncomputable section

attribute [fun_prop] Continuous.mul_const

open _root_.Function _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.MulOpposite _root_.Set _root_.Set.Notation _root_.Topology _root_.Units

variable {X Y : Type _} [TopologicalSpace X] [TopologicalSpace Y] {s K : Set X} {f : Y → X}

variable {E : Type _} [NormedAddCommGroup E] [MeasurableSpace X] [OpensMeasurableSpace X]
  {ν : Measure X} [IsFiniteMeasureOnCompacts ν] {f : X → E}

namespace New

/-! ### Unitary groups -/

section Unitary

variable {m n R S : Type*} [Fintype n] [CommRing R] [CommRing S] [StarRing R] [StarRing S]

variable [DecidableEq n]

variable {J : Matrix n n R}

namespace U

/-- In the unitary group of the identity matrix, the inverse is the conjugate transpose. -/
lemma inv_val_eq_conjTranspose (g : U (1 : Matrix n n R)) :
    ((g⁻¹ : U (1 : Matrix n n R)) : Matrix n n R) = (g : Matrix n n R)ᴴ := by
  simpa using form_mul_inv_eq g

end U

end Unitary

/-! ### Topology of unitary groups -/

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Adeles.AdditiveCharacter
attribute [-instance] _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGfForall𝔸f _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instMeasureSpaceSubtype𝔸fMemAddSubgroupSelfAdjoint
namespace GRHReadable.AddChar end GRHReadable.AddChar
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The additive character, Haar measures and the rational lattice in the adeles

The adeles `New.𝔸` of a number field `E` are one copy of `ℂ` for each infinite place, times the
finite adeles `New.𝔸f`; this is the adele ring when `E` is totally complex. `New.Ô` is the ring of
integral finite adeles. The file defines the standard additive character and the Haar measures
used in Fourier analysis on `New.𝔸`. For a totally complex field `E`, it proves that `E`, embedded
diagonally by `New.toAdele`, is a cocompact lattice of covolume one, and so are vectors and matrices
over `E`. The proof uses a fundamental domain built from a fractional ideal.

## Main definitions and results

* `New.ψf`: the character of the finite adeles that is trivial on `New.Ô` (`New.ψf_eq_one_of_mem`)
  and is `𝐞 (tr a)` on `a ∈ E` (`New.ψf_coe`), where `𝐞 t = exp (2πi t)`. These two properties
  define it, since every finite adele is an element of `E` plus an integral one.
* `New.stdAddChar`: its product with `𝐞 (-∑_w 2 re x_w)`. Here `x_w` is the component of the adele
  at the infinite place `w`.
* `New.volume_Ô`: `volume` on the finite adeles gives `New.Ô` the mass `New.volÔ`. On a completion
  `New.LocField w`, `volume` gives the local integers mass one (`New.volume_LocInt`). On the adeles
  it is the product with Lebesgue measure on each `ℂ`.
* `New.ratAdeles`, `New.ratVectors`, `New.ratMatrices`: the rational points, vectors and matrices.
* `New.HasFundDomain`: a compact set contains a fundamental domain of volume one.
* `New.IsCovolOneLattice`: a discrete cocompact subgroup whose quotient measure has mass one.

Notions from other files:
* `New.LocField`, `New.LocInt`: The completion E_w of E at the finite place w and its ring of
  integers.
* `New.PlaceEmbedding E`: a choice, for each infinite place `w`, of a complex embedding `Φ w` of
  `E` that induces `w`. The map `New.toAdele` uses these embeddings at the infinite places.

## Relation to the literature

For totally complex `E` the file proves a known result: a number field is a discrete subgroup of its
adeles with compact quotient, here with a measure for which the covolume is one.
-/

noncomputable section

/-!
## A fundamental domain for a fractional ideal and its volume

`New.exists_fundDomain_prod` builds a fundamental domain `F ×ˢ O` for a number field `I` acting by
translations on `V × W` (in the applications: infinite part times finite part of adeles), with `F` a
fundamental parallelotope of a fractional ideal, and gives the volume of `F`.
-/

/-!
## The standard additive character and the Haar measures on adeles

Instances give the topological and measurable structure of the adeles, the finite adeles, the
completions `New.LocField w` and the unitary groups `New.U J` of complex matrices.
-/

section AdditiveCharDefs

open _root_.NumberField _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.FourierTransform _root_.Algebra _root_.GRHReadable.AddChar _root_.AddChar _root_.QuotientAddGroup

namespace New

variable (E : Type*) [Field E] [NumberField E]

/-! ### The standard additive character and the mass of the integral adeles -/

variable {E} {n : Type*} (w : FinPlace E) [Fintype n] [DecidableEq n] (J : Matrix n n ℂ)

/-! ### The finite character, and further instances -/

deriving instance PolishSpace, LocallyCompactSpace, BorelSpace, IsTopologicalRing,
  MeasurableSingletonClass for 𝔸 E

end New

end AdditiveCharDefs

/-! ## Rational points as a cocompact lattice of covolume one -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Adeles.StrongApproximation
attribute [-instance] _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.wittAction
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Standard character, self-duality, strong approximation and one-sided Poisson summation

Let `E` be a totally complex field with adele ring `New.𝔸 E`, and let `New.toAdele` be the diagonal
embedding of `E`. `New.stdAddChar` is the standard additive character, and its finite part `New.ψf`
is trivial on the integral adeles `New.Ô`. The file shows that, over a CM field, rational points of
unitary groups are discrete in the adelic group. It treats the conductor and nondegeneracy of the
character, proves that `E` is its own annihilator (also for matrices), and proves strong
approximation for adeles and adelic matrices. It ends with a one-sided Poisson summation inequality
and the compact open group given by the inverse different among self-adjoint finite adeles.

## Main definitions and results

* `New.Space.discreteTopology_Gamma`: `New.Space.Γ` is discrete, because the rational matrices
  `New.ratMatrices` are discrete among the adelic ones. So the image under `New.Space.ratEmbed` of
  any subgroup is discrete.
* `New.stdAddChar_toAdele`, `New.mem_ratAdeles_of_stdAddChar_eq_one`: for `E` totally complex,
  `New.stdAddChar` is trivial on `E`. An adele that pairs trivially with all of `E` lies in `E`. So
  `E` is its own annihilator.
* `New.isDualFamily_ratAdeles`: the characters `x ↦ stdAddChar E (toAdele a * x)`, `a : E`, form a
  dual family for the adeles modulo `E`.
* `New.isDualFamily_ratMatrices`: the same for matrices, with the trace pairing.
* `New.strong_approximation`: strong approximation; `E` plus the adeles supported on a nonempty set
  `S` of finite places is dense in the adeles.
* `New.Exchange.denseRange_rat_matrix_add`: strong approximation for matrices.

Notions from other files:
* `New.𝔸f E`, `New.Ô E`: the finite adeles of `E` and the subring of integral finite adeles.
* `New.PlaceEmbedding.Φ`: a chosen complex embedding `Φ w` of `E` for each infinite place `w`; the
  adele ring `New.𝔸 E` is the product of one copy of `ℂ` for each `w` with `New.𝔸f E`.
* `New.ratAdeles`, `New.ratMatrices`: the images of `E` and of the matrices over `E` under
  `New.toAdele`, as additive subgroups.
* `New.IsDualFamily B₀ χ`: `i ↦ χ i` is an injective homomorphism to the continuous unitary
  characters trivial on `B₀`, and the common kernel of the `χ i` lies in `B₀`.

## Relation to the literature

Known result: Self-duality of a number field in its adeles, strong approximation and a Poisson
inequality. For totally complex fields only, the field is shown to be its own annihilator and the
pairing is shown to be non-degenerate. Strong approximation omits a nonempty set of finite places
and is deduced from duality. Poisson summation is proved only as an inequality, for nonnegative
integrable functions that are lower semicontinuous at the rational points of the sum. Source: J.
Tate, Fourier analysis in number fields and Hecke's zeta-functions, thesis 1950, in Cassels-Fröhlich
ch. XV, Theorem 4.1.4; for strong approximation, Cassels, ch. II §15.

See also `Lib.Adelic.Unitary.WeakApproximation`.
-/

/-!
## Rational points of a space embed injectively and discretely

For a hermitian space `V = (J, x)` (`New.Space`: a matrix `J` over the CM field `E` and an adelic
change of basis `x` that brings it to the standard form), `New.Space.ratEmbed` sends a rational
point `γ` of the unitary group of `J` to `x⁻¹ γ x` in the adelic group `New.G` (its underlying
adelic matrix is `adeleMatrix`), and `New.Space.embFin` is its finite part.
-/

namespace New

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.Function _root_.Subtype

variable {E : Type*} [Field E] [CMType E]
  {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ} (V : Space E n s)

namespace Space

lemma adeleMatrix_ratEmbed (γ : U V.J) :
    (V.ratEmbed γ).adeleMatrix = V.x⁻¹ * ((γ : GL n E) : Matrix n n E).map toAdele * V.x := rfl

end Space

end New

/-!
## The standard adelic additive character: conductor, nondegeneracy, E self-dual

The finite part `New.ψf` sends `a` in `E` to exp(2πi Tr a).

* `New.forall_ψf_mul_eq_one_iff`: the annihilator of `New.Ô` is given by the inverse different.
-/

/-! ## A totally complex field is its own annihilator in its adeles, also for matrices -/

/-!
## Strong approximation for adeles and density of E at infinity

* `New.Exchange.idemAdele`: the idempotent adele that is `1` at the finite places in `S` and `0`
  elsewhere.
-/

/-! ## Strong approximation for adelic matrices -/

/-!
## One-sided Poisson summation on the adeles

The main result is `New.IsDualFamily.sum_le_of_fourier`: a finite sum of a non-negative integrable
function over rational points is at most any bound for the finite sums of the absolute values of its
Fourier transform over `E`. Only lower semicontinuity at these points is needed. The proof smooths
the function by a bump on the compact quotient of the adeles by `E` (`New.ratAdeles`) and applies
Fourier inversion there, with the standard character `New.stdAddChar`.
-/

/-!
## The inverse different in self-adjoint adeles is compact and open

`New.selfAdjointCodifferent E M` is the group of self-adjoint finite adeles `z` (those with
`z̄ = z`) for which `M z` lies in the inverse different. For `M = 1` it normalises the Haar measure
on the self-adjoint finite adeles.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Adeles.IdeleModulus
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.below_comap _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The module of an idele, Haar measure scaling and the norm map on finite adeles

This file studies the module of an idele of a number field `E`, its relation to Haar measure, and
its behaviour under norms. Here `New.𝔸 E` has one copy of `ℂ` for each infinite place. The module
`New.ideleAbs` is therefore the product of the squared norms at the infinite places and of the norms
at the finite places. The generalised index `New.genIndex a` of a finite idele, defined through the
scaling of Haar measure, is the inverse of its module; it is `[Ô : a Ô]` when `a` is integral. For
an extension `L / K` of number fields, the algebra norm `New.adeleNorm` on finite adeles preserves
the module.

## Main definitions and results

* `New.ideleAbs`: the module is multiplicative, and it is a continuous positive character
  (`New.continuous_ideleAbs`, `New.ideleAbs_pos`).
* `New.ideleAbs_toAdele`: the product formula for the diagonal embedding `New.toAdele`, for a
  totally complex `E`.
* `New.finIdeleAbs`: the module `∏ ‖x_w‖` of a finite idele; `New.finIdeleAbs_principalIdele` is the
  finite part of the product formula.
* `New.genIndex_eq_inv_finIdeleAbs`, `New.genIndex_eq_inv_norm`: for a finite idele, or an element
  of `E_wˣ`, the index `New.genIndex` is the inverse of its module.
* `New.map_mulVec_haar_finAdele`, `New.volume_map_mulVec_adele`, `New.volume_map_mul_mul_adele`:
  pushing Haar measure forward along `x ↦ a x` or `x ↦ a x b` divides it by the module of the
  determinant of that map.
* `New.finIdeleAbs_adeleNorm`: the norm keeps the module `New.finIdeleAbs` of a finite idele.

Notions from other files:
* `New.𝔸f E`, `New.Ô E`: the finite adeles of `E`, and the subring of those that are integral at
  every finite place.
* `New.FinPlace E`, `New.LocField w`: the finite places of `E` and the completion `E_w`; `w.q` is
  the order of the residue field at `w`, and `w.below K` is the place of a subfield `K` below `w`.
* `New.locIdele w x`: the finite idele with component `x` at `w` and `1` elsewhere.
* `New.idelesUnitOff S`: the finite ideles that are units at all places outside `S`.
* `New.genIndex a`: the inverse of the factor by which multiplication by a unit `a` scales Haar
  measure, and `0` for a non-unit.

## Relation to the literature

Known result: the module of an idele, the product formula and the scaling of Haar measure.

Part of a known result: functoriality of ideles under the norm map, restricted here to the module
and to supports.
-/

/-!
## The module of an idele and the product formula

* `New.ideleAbs_star`, `New.ideleAbs_eq_one_of_mem_unitary`: for a CM field, the module is invariant
  under conjugation, and unitary ideles have module `1`.
-/

/-!
## Scaling of Haar measure by the module

The index `New.genIndex` is first compared with the module. Both are multiplicative, so at a single
place `w` it is enough, by `New.eq_norm_inv_of_uniformizer`, to treat uniformisers, whose index is
the order `w.q` of the residue field.

Conventions: `v` is the multiplicative valuation, `exp (-1)` on uniformisers.
-/

/-!
## The generalised index of a field element

* `New.genIndex_natCast`: for a natural number `k` and a CM field `E` it is `(k ^ r) ^ 2`, with
  `r` the number of infinite places of `E`.
-/

/-!
## The norm map on finite adeles

For an extension `L / K` of number fields the finite adeles of `L` are a finite free module over
those of `K` (`New.adeleBasis`), so they have an algebra norm `New.adeleNorm`. It is continuous and
extends the field norm, so identities can be checked on the dense field.
-/

/-!
## Preservation of the module by the norm, and local norms

* `New.norm_localNorm`, `New.v_localNorm`: for an idele with one component `y` at `w`
  (`New.locIdele`), the norm at the place below has absolute value `‖y‖` and valuation `v y ^ f`,
  where `f` is the residue degree.

The local statements follow from the global one, which rests on the product formula and the
finiteness of the class group.
-/

section NormAbsValue

open _root_.NumberField _root_.WithZeroMulInt _root_.NumberField.FinitePlace _root_.Algebra _root_.Valued _root_.NumberField.HeightOneSpectrum

namespace New

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  {w : FinPlace L}

/-- The norm from `L` to `K` keeps the module `New.finIdeleAbs`, the product of the normalised
absolute values of the components, of a finite idele. -/
lemma finIdeleAbs_adeleNorm (y : (𝔸f L)ˣ) :
    finIdeleAbs (Units.map (adeleNorm K L) y) = finIdeleAbs y := by
  -- The class number `n` is not zero, and `y ^ n` is a principal idele times an idele `u` whose
  -- components are units of the local integers; both sides are nonnegative and multiplicative.
  obtain ⟨_, ⟨x, rfl⟩, u, hu, hxu⟩ := Subgroup.mem_sup.1 (pow_classNumber_mem_principal_sup y)
  have h_map : Units.map (adeleNorm K L) (principalIdele x) = principalIdele (x.map (norm K)) :=
    Units.ext (adeleNorm_algebraMap K L x.val)
  -- `u` and its norm have valuation one at every place
  have h_abs_u : finIdeleAbs u = 1 := ideleAbs_finIdeleIncl_eq_one hu
  have h_abs_norm_u : finIdeleAbs (Units.map (adeleNorm K L) u) = 1 := by
    simp [finIdeleAbs_apply, norm_def, v_adeleNorm_eq_one hu]
  refine (pow_left_inj₀ ideleAbs_pos.le ideleAbs_pos.le (classNumber_ne_zero L)).1 ?_
  calc finIdeleAbs (.map (adeleNorm K L) y) ^ classNumber L
    _ = finIdeleAbs (principalIdele (x.map (norm K))) := by
      simp [← map_pow, ← hxu, h_map, h_abs_norm_u]
    -- the module of `x` is `|N x|⁻¹` (product formula), and norms are transitive
    _ = finIdeleAbs (principalIdele x * u) := by simp [Algebra.norm_norm, h_abs_u]
    _ = finIdeleAbs y ^ classNumber L := by rw [hxu, map_pow]

/-- The local norm from `L_w` to the completion of `K` at the place below `w` keeps the normalised
absolute value. -/
@[simp]
lemma norm_localNorm (y : (LocField w)ˣ) : ‖(localNorm K w y).val‖ = ‖y.val‖ := by
  -- apply `finIdeleAbs_adeleNorm` to the idele supported at `w`; its norm is supported at the place
  -- below
  simp [← finIdeleAbs_locIdele, ← adeleNorm_locIdele, finIdeleAbs_adeleNorm]

end New

end NormAbsValue
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.BaseChange.Defs
attribute [-instance] _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Twisted norms, matching pairs and base change maps for unitary groups

This file sets up base change for unitary groups along a ring endomorphism `σ` of finite order.
Finally it defines the Galois action on `New.Gf E' n` and the base change map from the finite adelic
unitary group `New.Gf E n`, the matrices `g` over the finite adeles with `gᴴ g = 1`, for an
extension `E'/E` of CM fields.

## Main definitions and results

* `New.twistedNorm`: the twisted norm `δ · τ δ ⋯ τ^(p-1) δ` in a monoid. `New.twistedNorm_conj`
  shows that twisted conjugation of `δ` conjugates the norm. `New.twistedNorm_mem` and
  `New.map_twistedNorm` show that it respects stable subgroups and equivariant maps.
* `New.IsTameAtLevel`: the conditions on a ring endomorphism `σ` and a level `m` under which descent
  works.
* `New.IsRootQuotient`, `New.IsNormRoot`: a polynomial `z`, depending only on the characteristic
  polynomial of `γ`, that gives a candidate `a = z(γ) / z(γ)ᴴ` for an element of norm `γ`.
* `New.IsMatchingPair`: `φ` is invariant under twisted conjugation by `K`, and `f` and `φ` match
  point by point along `γ ↦ a`.
* `New.CocyclesSplit`: the cocycles in `K` are coboundaries on the support of `u`.
* `New.baseChangeGf`: the map `Gf E n → Gf E' n` induced by the inclusion of finite adeles.

Notions from other files:
* `New.U J`: the unitary group of a matrix `J` over a commutative ring with involution, the `g` in
  `GL_n(R)` with `gᴴ J g = J`. In this file `J = 1`.
* `New.U.map`: for a ring homomorphism `f` commuting with the involutions and carrying `J` to `J'`,
  the homomorphism `U(J) → U(J')` applying `f` to each entry.
* `New.FinPlace E`: the finite places of a number field `E`. For a finite place `u`, `u.comap f` is
  the place below `u` along a ring homomorphism `f`, and `u.below E` is the place of `E` below `u`.
* `New.adeleMap`: for an embedding of number fields, the induced ring homomorphism of finite adeles.

## Relation to the literature

Known; see `Lib.GaloisRep.BaseChange.PrimeDegreeTransfer` for sources.
-/

namespace New

/-! ## Twisted norms, tame actions and profinite rings -/

section TwistedNorm

variable {G R n M Γ : Type*} [Group G] [Monoid M] [Monoid Γ] [CommRing R] [Fintype n]
  [DecidableEq n] (τ : M →* M) (σ : R →+* R) (p : ℕ) [StarRing R]

/-- The ring endomorphism `σ` acts tamely at level `m`: (a) `σ m = m`; (b) some `e` has trace
`∑ i < p, (σ ^ i) e` congruent to `1` modulo `m`; (c) `σ ^ p = 1`; (d) `0 < p`; (e) for `0 < i < p`,
every prime ideal `P` modulo which `σ ^ i` is the identity contains `m`, so there is no inertia at
the primes that do not contain `m`. -/
def IsTameAtLevel (m : R) : Prop :=
  σ m = m ∧
  (∃ e : R, m ∣ ∑ i ∈ Finset.range p, (σ ^ i) e - 1) ∧
  σ ^ p = 1 ∧ 0 < p ∧
  ∀ i ∈ Set.Ioo 0 p, ∀ (P : Ideal R) [Ideal.IsPrime P], (∀ x : R, (σ ^ i) x - x ∈ P) → m ∈ P

/-- A form of profiniteness that allows passing to the limit. Every sequence `x` has exactly one `L`
such that, for each natural number `M ≠ 0`, `M` divides `x N - L` for all `N` in a set of the
hyperfilter (a fixed ultrafilter on `ℕ` that contains the cofinite sets). For the topology given by
the ideals `(M)`, existence of `L` is a form of compactness and uniqueness says that only `0` is
divisible by every `M ≠ 0`. -/
def IsProfiniteRing (R : Type*) [CommRing R] : Prop :=
  ∀ x : ℕ → R, ∃! L : R, ∀ M ≠ (0 : ℕ), ∀ᶠ N : ℕ in Filter.hyperfilter ℕ, Nat.cast M ∣ x N - L

end TwistedNorm

/-!
## Matching pairs and split cocycles

This section states when test functions on a set `A` (a unitary group over the base, mapped by `j`)
and on the unitary group over `R` match in base change. Here `σ` is a ring endomorphism of `R` that
commutes with `star`. `New.U.mapEnd h` is the action of `σ` on the unitary group, `New.twistedNorm`
is the twisted norm of length `q`, and `u : R` selects the places concerned. "The support of `u`"
means where `u` is `1`, as for an idempotent, though nothing here assumes `u * u = u`. The
conditions multiply by `u` or by `1 - u`.
-/

/-! ## Base change and Galois action on finite adelic points -/

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.LinearAlgebra.MatrixPolynomials
attribute [-instance] _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Minors, polynomials of matrices and twisted norms

This file contains general lemmas on matrices over commutative rings, and three definitions used
elsewhere: a minor of a matrix of variables, a non-degeneracy condition on a trace form and a
freeness condition on a family of integers.

## Main definitions and results

* `New.Rows.variableMinor_ne_zero`: a minor of a matrix of variables with distinct rows and distinct
  columns is not zero.
* `New.IsTraceNondeg r`: the trace form is non-degenerate on the span of the matrices `r g`.
* `New.HasNoSmallRelations e`: here `e : Fin n → ℤ`, with `n` a natural number. A sum of at most
  `(n + 1) ^ 2` of the integers `e i`, together with the number of terms, determines how often each
  `e i` occurs.
* `New.det_eval_eq_zero_iff_not_linearIndependent`: over a field, finitely many functions
  `v j : X → k` are linearly dependent if and only if all the determinants `det (v j (x i))` vanish.
* `New.charpoly_dvd_charpoly_aeval_comp`, `New.isUnit_aeval_iff_isCoprime`: the characteristic
  polynomial of `Y` divides that of `q(Y)` composed with `q`, and `z(Y)` is invertible iff `z` is
  coprime to the characteristic polynomial of `Y`.
* `New.exists_gl_map_eq_of_fixed`: an invertible matrix fixed by `σ` lifts along any injective
  ring map whose image contains the fixed points of `σ`.

Notions from other files:
* `New.twistedNorm τ p δ`: the product `δ · τ(δ) ⋯ τ^(p-1)(δ)` in a monoid `M`, for `τ : M → M`.
-/

/-! ## A nonvanishing minor of the matrix of variables -/

/-! ## Trace forms, free integers and vanishing minors -/

/-!
## Polynomials evaluated at matrices, fixed matrices and twisted norms

`New.star_aeval`, `New.map_aeval_matrix` and `New.aeval_semiconj` say that `z(Y)` is compatible
with star, with ring maps and with intertwining matrices.
-/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Polynomial _root_.Matrix.GeneralLinearGroup _root_.GRHReadable.Finset _root_.Finset _root_.Algebra

variable {R S n m : Type*} [CommRing R] [CommRing S] [Fintype n] [DecidableEq n] {σ : S →+* S}
  [Fintype m] {ψ : R →+* S} {c : Matrix m n R} {x Y : Matrix n n R}

/-- For an `R`-algebra `A` with compatible star structures, the star of `q(x)` is the value at
`star x` of the polynomial obtained from `q` by applying the star of `R` to its coefficients. -/
lemma star_aeval {A : Type*} [StarRing R] [Ring A] [StarRing A] [Algebra R A] [StarModule R A]
    (x : A) (q : R[X]) : star (aeval x q) = aeval (star x) (q.map (starRingEnd R)) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial i a =>
    simp only [Polynomial.map_monomial, aeval_monomial, ← Algebra.smul_def, star_smul, star_pow,
      starRingEnd_apply]

/-- Applying the ring map `ψ` to the entries of `z(Y)` gives the value at the matrix `Y.map ψ` of
the polynomial `z.map ψ`. -/
lemma map_aeval_matrix (ψ : R →+* S) (Y : Matrix n n R) (z : R[X]) :
    (aeval Y z).map ψ = aeval (Y.map ψ) (z.map ψ) := by
  induction z using recOnHorner with
  | M0 => simp
  | MC p a _ _ ih => simp [algebraMap_eq_diagonal, Matrix.map_add, ih]
  | MX p _ ih => simp [ih]

/-- The twisted norm `z · σ(z) ⋯ σ^(p-1)(z)` of a polynomial `z`, with `σ` acting on coefficients,
is the product of the polynomials `z.map (σ ^ i)` for `i < p`. -/
lemma twistedNorm_map_eq_prod {σ : R →+* R} (p : ℕ) (z : R[X]) :
    twistedNorm (Polynomial.map σ) p z = ∏ i ∈ range p, z.map (σ ^ i) := by
  induction p generalizing z with
  | zero => simp [twistedNorm]
  | succ p ih =>
    have h_succ (i : ℕ) : z.map (σ ^ (i + 1)) = (z.map σ).map (σ ^ i) := by
      rw [pow_succ, RingHom.mul_def, Polynomial.map_map]
    calc twistedNorm (Polynomial.map σ) (p + 1) z
        = z * twistedNorm (Polynomial.map σ) p (z.map σ) := by simp [twistedNorm]
      _ = ∏ i ∈ range (p + 1), z.map (σ ^ i) := by
        simp [ih, h_succ, prod_range_succ', RingHom.one_def, mul_comm]

/-- The characteristic polynomial of `Y` divides `χ(q(X))`, where `χ` is the characteristic
polynomial of `q(Y)`. -/
lemma charpoly_dvd_charpoly_aeval_comp (q : R[X]) : Y.charpoly ∣ (aeval Y q).charpoly.comp q := by
  -- In `R[X][X]` the polynomial `C X - X` divides `C q - q.map C`. Evaluate the outer variable at
  -- `Y`, so that `X - Y` divides `q(X) - q(Y)` as matrices over `R[X]`, and take determinants.
  have h_poly : (C X - X : R[X][X]) ∣ C q - q.map C := by
    simpa [eval_map] using ((q.map C).map C).sub_dvd_eval_sub (C X) X
  have h_mat : charmatrix Y ∣ scalar n q - (aeval Y q).map C := by
    simpa [charmatrix, map_aeval_matrix, algebraMap_eq_diagonal, Pi.algebraMap_def] using
      aeval_dvd (Y.map C) h_poly
  have h_det : det (scalar n q - (aeval Y q).map C) = (aeval Y q).charpoly.comp q := by
    rw [← eval_charpoly, charpoly_map, eval_map, Polynomial.comp]
  simpa only [coe_detMonoidHom, h_det, ← charpoly.eq_def] using map_dvd detMonoidHom h_mat

/-- The matrix `z(Y)` is invertible if and only if the polynomial `z` is coprime to the
characteristic polynomial of `Y`. -/
lemma isUnit_aeval_iff_isCoprime {z : R[X]} : IsUnit (aeval Y z) ↔ IsCoprime Y.charpoly z := by
  refine ⟨fun h_unit ↦ ?_, fun ⟨a, b, hab⟩ ↦ .of_mul_eq_one_right (aeval Y b) ?_⟩
  · -- `charpoly Y` divides `q ∘ z` for `q = charpoly (z(Y))`, and `q ∘ z` is congruent modulo `z`
    -- to the unit `q(0) = ± det z(Y)`.
    set q : R[X] := (aeval Y z).charpoly
    have h_coeff : IsUnit (q.coeff 0) := by
      rw [isUnit_iff_isUnit_det, det_eq_sign_charpoly_coeff] at h_unit
      exact isUnit_of_mul_isUnit_right h_unit
    have h_comp : q.comp z = C (q.coeff 0) + z * q.divX.comp z := by
      conv_lhs => rw [← q.divX_mul_X_add]
      simp [add_comm, mul_comm]
    refine .of_isCoprime_of_dvd_left ?_ (charpoly_dvd_charpoly_aeval_comp z)
    rw [h_comp, IsCoprime.add_mul_left_left_iff]
    exact isCoprime_one_left.of_isCoprime_of_dvd_left (h_coeff.map C).dvd
  · -- Evaluate the Bézout relation at `Y` and use the Cayley-Hamilton theorem.
    simpa [aeval_self_charpoly] using congrArg (aeval Y) hab

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.Hilbert90.TameActions
attribute [-instance] _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instMeasureSpaceSubtype𝔸fMemAddSubgroupSelfAdjoint
attribute [-simp] _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adeleNorm_algebraMap _root_.GRHReadable.New.adeleNorm_star _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.det_star _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.finIdeleAbs_locIdele _root_.GRHReadable.New.finIdeleAbs_principalIdele _root_.GRHReadable.New.genIndex_algebraMap _root_.GRHReadable.New.ideleAbs_nonneg_and_ne_zero _root_.GRHReadable.New.ideleAbs_pos _root_.GRHReadable.New.ideleAbs_star _root_.GRHReadable.New.ideleAt_locIdele _root_.GRHReadable.New.ideleAt_locIdele_of_ne _root_.GRHReadable.New.locIdele_apply_of_ne _root_.GRHReadable.New.locIdele_apply_self _root_.GRHReadable.New.mem_idelesUnitOff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdAddChar_toAdele _root_.GRHReadable.New.stdSpace_embFin _root_.GRHReadable.New.volume_selfAdjointCodifferent_one _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Hilbert 90 for GL_n and units under tame actions on Artinian, finite or profinite rings

This file gives versions of Hilbert's theorem 90, with congruence conditions, for a ring
endomorphism `σ` of finite order of a finite, Artinian or profinite ring. It proves Hilbert 90 for
`GL n` and for units at level `m`, and the surjectivity of the norm onto fixed units `≡ 1 mod m`.
`New.IsTameAtLevel σ p m` means: `σ ^ p = 1` with `0 < p`, `σ m = m`, some element has trace `1`
modulo `m`, and no `σ ^ i` with `0 < i < p` is trivial modulo a prime not containing `m`.
`New.IsProfiniteRing R` means: every sequence `x` has a unique `L` with `x N ≡ L` modulo each
natural number `M ≠ 0`, for `N` in a set of the hyperfilter.
`New.twistedNorm τ p δ` is the twisted norm `δ · τ δ ⋯ τ^(p-1) δ` of `δ` in a monoid.

## Main definitions and results

* `New.IsTameAtLevel.hilbert90_gl`, `New.IsTameAtLevel.hilbert90_unit`: a cocycle `≡ 1 mod m` is a
  coboundary of an element `≡ 1 mod m`, for `GL n` and for units.
* `New.IsTameAtLevel.exists_prod_range_pow_apply_eq`: a fixed unit `≡ 1 mod m` is the norm of a unit
  `≡ 1 mod m`.
* `New.IsProfiniteRing.exists_algHom_semiconj`, `New.IsProfiniteRing.finite_quotient_natCast`,
  `New.isTameAtLevel_quotientNatMap`, bundled in
  `New.IsTameAtLevel.exists_algHom_semiconj_quotientNatMap`: a limit map from the finite quotients
  `R ⧸ (N !)` reduces the profinite case to the finite one.

## Relation to the literature

Known result: Hilbert 90 for GL_n and norm surjectivity on units, cyclic action, congruence level.
This is done over Artinian, finite or profinite rings, where the action need only be free away from
an invariant element m and have an element of trace one modulo m. Cocycles, coboundaries and units
are congruent to 1 modulo m. Source: A. Speiser 1919;
J.-P. Serre, Corps locaux, 1962, Ch. X §1 Prop. 3 and Ch. V §2; S. Chase, D. Harrison, A. Rosenberg,
Galois theory and Galois cohomology of commutative rings, Mem. AMS 52, 1965; for the norm on O[γ],
P. Scholze, The Langlands-Kottwitz approach for some simple Shimura varieties, 2013, Lemma 2.2.
-/

section TameDescent

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.Filter _root_.GRHReadable.Subgroup _root_.Subgroup _root_.Nat _root_.Finset.Nat _root_.Filter.Nat _root_.Function _root_.GRHReadable.Ideal _root_.Ideal _root_.Quotient _root_.Ideal.Quotient _root_.MulEquiv _root_.Algebra _root_.Ideal.Algebra

namespace New

variable {R n B V : Type*} [CommRing R] [CommRing B] [Fintype n] [DecidableEq n]
  {σ : R →+* R} {p : ℕ} {m x : R} {θ : B →+* B} [AddCommGroup V] [Module R V]

/-! ### The five conditions of a tame action -/

lemma IsTameAtLevel.apply_eq_self (h_tame : IsTameAtLevel σ p m) : σ m = m := h_tame.1

/-- For a tame action at level `m`, some `e` has trace `∑ i < p, (σ ^ i) e` congruent to `1`
modulo `m`. -/
lemma IsTameAtLevel.exists_dvd_sum_sub_one (h_tame : IsTameAtLevel σ p m) :
    ∃ e : R, m ∣ ∑ i ∈ range p, (σ ^ i) e - 1 :=
  let ⟨_, h_trace, _⟩ := h_tame; h_trace

lemma IsTameAtLevel.pow_eq_one (h_tame : IsTameAtLevel σ p m) : σ ^ p = 1 :=
  let ⟨_, _, h_pow, _⟩ := h_tame; h_pow

lemma IsTameAtLevel.pos (h_tame : IsTameAtLevel σ p m) : 0 < p :=
  let ⟨_, _, _, hp, _⟩ := h_tame; hp

/-- No inertia away from the level: if `0 < i < p` and `σ ^ i` is the identity modulo a prime `P`,
then `m ∈ P`. -/
lemma IsTameAtLevel.mem_of_forall_sub_mem (h_tame : IsTameAtLevel σ p m) {i : ℕ}
    (hi : i ∈ Set.Ioo 0 p) (P : Ideal R) [P.IsPrime] (h_triv : ∀ y : R, (σ ^ i) y - y ∈ P) :
    m ∈ P :=
  let ⟨_, _, _, _, h_inertia⟩ := h_tame; h_inertia i hi P h_triv

/-! ### Norms, traces and examples of tame actions -/

lemma isTameAtLevel_one : IsTameAtLevel 1 1 m :=
  ⟨rfl, ⟨1, by simp⟩, one_pow 1, one_pos, fun i ⟨_, _⟩ ↦ by omega⟩

/-- If a ring endomorphism `σ` of a commutative ring `R` has `σ ^ 2 = 1`, some `x - σ x` is a unit,
and `σ m = m`, then `σ` acts tamely (`New.IsTameAtLevel`) at level `m` with exponent `2`. -/
lemma IsTameAtLevel.of_sq_eq_one_of_isUnit_sub (hσ : σ ^ 2 = 1) (hx : IsUnit (x - σ x))
    (hm : σ m = m) :
    IsTameAtLevel σ 2 m := by
  obtain ⟨z, hz⟩ := hx.exists_right_inv
  have hσσ (y : R) : σ (σ y) = y := by simpa [sq] using RingHom.congr_fun hσ y
  -- `σ` negates `x - σ x`, hence also its inverse `z`, so `x * z` has trace `(x - σ x) * z = 1`
  have h_map : (σ x - x) * σ z = 1 := by simpa [hσσ] using congrArg σ hz
  have hσz : σ z = -z := by linear_combination (-σ z) * hz - z * h_map
  refine ⟨hm, ⟨x * z, ?_⟩, hσ, two_pos, ?_⟩
  · have h_trace : x * z + σ x * σ z = 1 := by linear_combination σ x * hσz + hz
    simp [sum_range_succ, h_trace]
  · -- `σ` is not trivial modulo any prime, since `x - σ x` is a unit
    intro i ⟨hi_pos, hi_lt⟩ P _ h_triv
    obtain rfl : i = 1 := by omega
    have h_mem : x - σ x ∈ P := sub_mem_comm_iff.mp (by simpa using h_triv x)
    exact P.mem_of_dvd hx.dvd h_mem

lemma isFixedPt_prod_range_pow_apply (hσ : σ ^ p = 1) : IsFixedPt σ (∏ i ∈ range p, (σ ^ i) x) :=
  map_prod_range_eq_self_of_periodic (σ : R →* R) (fun i ↦ (σ ^ i) x) (by rw [hσ, pow_zero])
    fun i ↦ by simp [iterate_succ_apply', -iterate_succ]

/-! ### Profinite rings -/

/-- The ring of integral finite adeles of a number field E satisfies the profiniteness condition
`New.IsProfiniteRing`. -/
lemma isProfiniteRing_intAdeles {E : Type*} [Field E] [NumberField E] : IsProfiniteRing (Ô E) := by
  -- `Ô E` is compact Hausdorff, so `x` has a unique limit along `hyperfilter ℕ`; the sets
  -- `M • Ô E`, `M ≠ 0`, are a basis of neighbourhoods of `0`, so this is the limit in
  -- `IsProfiniteRing`.
  intro x
  have h_compact : CompactSpace (Ô E) := isCompact_iff_compactSpace.mp isCompact_Ô
  have h_basis :
      (nhds (0 : 𝔸f E)).HasBasis (fun M : ℕ ↦ M ≠ 0) fun M : ℕ ↦ (fun y : 𝔸f E ↦ M • y) '' Ô E :=
    ⟨fun U ↦ by aesop (add simp mem_nhds_zero_finAdele_iff)⟩
  have key (L : Ô E) :
      (∀ M : ℕ, M ≠ 0 → ∀ᶠ N : ℕ in hyperfilter ℕ, (M : Ô E) ∣ x N - L) ↔
        ((hyperfilter ℕ).map x).lim = L := by
    -- the limit along the ultrafilter is a limit in the sense of `Tendsto` in `𝔸f E`
    rw [Ultrafilter.lim_eq_iff_le_nhds, Ultrafilter.coe_map]
    change _ ↔ Tendsto x (hyperfilter ℕ) (nhds L)
    rw [tendsto_subtype_rng, ← tendsto_sub_nhds_zero_iff, h_basis.tendsto_right_iff]
    simp [dvd_def, Subtype.ext_iff, eq_comm]
  simpa only [key] using existsUnique_eq'

/-- If `R` is profinite (`New.IsProfiniteRing`) and `B` is an additive retract of `R`, through
additive maps `i : B → R` and `r : R → B` with `r (i x) = x`, then `B` is profinite. -/
lemma IsProfiniteRing.of_retract (hR : IsProfiniteRing R) (i : B →+ R) (r : R →+ B)
    (hri : ∀ x : B, r (i x) = x) : IsProfiniteRing B := by
  -- The limit of `x` in `B` is `r` of the limit of `i ∘ x` in `R`. Both maps are additive, so they
  -- preserve divisibility by a natural number.
  intro x
  obtain ⟨L, hL, h_unique⟩ := hR (i ∘ x)
  -- `r` carries `M ∣ i (x N) - L` to `M ∣ x N - r L`
  have h_dvd_r (M N : ℕ) (h_dvd : (M : R) ∣ i (x N) - L) : (M : B) ∣ x N - r L := by
    obtain ⟨c, hc⟩ := h_dvd
    refine ⟨r c, ?_⟩
    simpa [hri, ← nsmul_eq_mul] using congrArg r hc
  -- `i` carries `M ∣ x N - y` to `M ∣ i (x N) - i y`
  have h_dvd_i (M N : ℕ) (y : B) (h_dvd : (M : B) ∣ x N - y) : (M : R) ∣ i (x N) - i y := by
    obtain ⟨c, hc⟩ := h_dvd
    refine ⟨i c, ?_⟩
    simpa [← nsmul_eq_mul] using congrArg i hc
  refine ⟨r L, fun M hM ↦ (hL M hM).mono fun N ↦ h_dvd_r M N, fun y hy ↦ ?_⟩
  -- a limit `y` of `x` gives the limit `i y` of `i ∘ x`
  have hiy : i y = L := h_unique (i y) fun M hM ↦ (hy M hM).mono fun N ↦ h_dvd_i M N y
  rw [← hiy, hri y]

omit [DecidableEq n] in
/-- If `R` is profinite (`New.IsProfiniteRing`), so is every ring `B` that is isomorphic as an
additive group to `n → R`, through `coords`, for a finite type `n`. -/
lemma IsProfiniteRing.of_addEquiv_pi (hR : IsProfiniteRing R) (coords : B ≃+ (n → R)) :
    IsProfiniteRing B := by
  -- `n → R` is profinite, with limits taken coordinatewise, and `B` is a retract of it.
  have h_pi : IsProfiniteRing (n → R) := by
    intro x
    -- `L k` is the limit of the `k`-th coordinates, and `hL` says that it is the only one
    obtain ⟨L, hL⟩ : ∃ L : n → R, ∀ (k : n) (L' : R),
        (∀ M : ℕ, M ≠ 0 → ∀ᶠ N : ℕ in hyperfilter ℕ, (M : R) ∣ x N k - L') ↔ L k = L' :=
      forall_existsUnique_iff.mp fun k ↦ hR fun N ↦ x N k
    refine ⟨L, fun M hM ↦ ?_, fun L' hL' ↦ ?_⟩
    · -- each coordinate converges, and `n` is finite
      filter_upwards [eventually_all.mpr fun k ↦ (hL k (L k)).mpr rfl M hM] with N hN
      exact pi_dvd_iff.mpr fun k ↦ by simpa using hN k
    · funext k
      refine ((hL k (L' k)).mp fun M hM ↦ ?_).symm
      exact (hL' M hM).mono fun N hN ↦ by simpa using pi_dvd_iff.mp hN k
  exact h_pi.of_retract coords.toAddMonoidHom coords.symm coords.left_inv

/-- If `R` is profinite (`New.IsProfiniteRing`) and `σ` is tame at level `0`, so that `σ ^ p = 1`
and some element of `R` has trace `1`, then the subring `σ.eqLocus 1` of elements fixed by `σ` is
profinite. -/
lemma IsProfiniteRing.eqLocus (hR : IsProfiniteRing R) (h_tame : IsTameAtLevel σ p 0) :
    IsProfiniteRing (σ.eqLocus 1) := by
  -- With `e` of trace one, `x ↦ ∑ i < p, σ^[i] (e * x)` is an additive retraction of `R` onto the
  -- fixed ring.
  obtain ⟨e, he⟩ := h_tame.exists_dvd_sum_sub_one
  have h_trace : ∑ i ∈ range p, σ^[i] e = 1 := by simpa [sub_eq_zero] using he
  have h_period (y : R) : σ^[p] y = y := by
    rw [← RingHom.coe_pow, h_tame.pow_eq_one, RingHom.coe_one, id_eq]
  have h_fixed (x : R) : IsFixedPt σ (∑ i ∈ range p, σ^[i] (e * x)) :=
    fixed_sum (σ : R →+ R) (fun i ↦ σ^[i] (e * x)) (h_period (e * x))
      fun i ↦ iterate_succ_apply' σ i (e * x)
  let retract : R →+ σ.eqLocus 1 :=
    .mk' (fun x ↦ ⟨∑ i ∈ range p, σ^[i] (e * x), h_fixed x⟩) fun x y ↦
      Subtype.ext (by simp [mul_add, sum_add_distrib])
  refine hR.of_retract (σ.eqLocus 1).subtype.toAddMonoidHom retract fun x ↦ Subtype.ext ?_
  -- for a fixed `x` the sum is the trace of `e` times `x`
  show ∑ i ∈ range p, σ^[i] (e * x) = x
  have hx_iter (i : ℕ) : σ^[i] (x : R) = x := iterate_fixed x.prop i
  simp only [iterate_map_mul, hx_iter, ← sum_mul, h_trace, one_mul]

/-! ### Passing to finite quotients and descent at a prime -/

/-- Tameness passes along a ring homomorphism `f : R →+* B` that intertwines `σ` with an
endomorphism `θ` of `B`, provided `θ ^ p = 1`; the level becomes `f m`. -/
lemma IsTameAtLevel.of_semiconj (h_tame : IsTameAtLevel σ p m) (f : R →+* B) (hf : Semiconj f σ θ)
    (hθ : θ ^ p = 1) : IsTameAtLevel θ p (f m) := by
  obtain ⟨e, he⟩ : ∃ e : R, m ∣ ∑ i ∈ range p, (σ ^ i) e - 1 := h_tame.exists_dvd_sum_sub_one
  -- `f` intertwines the powers of `σ` with those of `θ`
  have h_pow (i : ℕ) (y : R) : (θ ^ i) (f y) = f ((σ ^ i) y) := by
    rw [RingHom.coe_pow, RingHom.coe_pow, (hf.iterate_right i).eq]
  have h_trace : f m ∣ ∑ i ∈ range p, (θ ^ i) (f e) - 1 := by simpa [h_pow] using map_dvd f he
  refine ⟨IsFixedPt.map h_tame.apply_eq_self hf, ⟨f e, h_trace⟩, hθ, h_tame.pos,
    fun i hi P _ h_triv ↦ ?_⟩
  have h_comap (y : R) : (σ ^ i) y - y ∈ P.comap f := by simpa [h_pow] using h_triv (f y)
  exact h_tame.mem_of_forall_sub_mem hi (P.comap f) h_comap

lemma span_natCast_le_comap (σ : R →+* R) (N : ℕ) : span {(N : R)} ≤ (span {(N : R)}).comap σ := by
  simp [span_le]

/-- The ring endomorphism of `R ⧸ (N)` induced by `σ`, for a natural number `N`. -/
def quotientNatMap (σ : R →+* R) (N : ℕ) : R ⧸ span {(N : R)} →+* R ⧸ span {(N : R)} :=
  quotientMap (span {(N : R)}) σ (span_natCast_le_comap σ N)

lemma quotientNatMap_mk (σ : R →+* R) (N : ℕ) (x : R) :
    quotientNatMap σ N (mk (span {(N : R)}) x) = mk (span {(N : R)}) (σ x) := rfl

/-- Let `R` be profinite (`New.IsProfiniteRing`) and `σ` a ring endomorphism of `R`. Some
`R`-algebra map `Λ` from the families of residues modulo `N !` to `R` carries the maps
`quotientNatMap σ (N !)` to `σ`. -/
lemma IsProfiniteRing.exists_algHom_semiconj (hR : IsProfiniteRing R) (σ : R →+* R) :
    ∃ Λ : (∀ N : ℕ, R ⧸ span {((N ! : ℕ) : R)}) →ₐ[R] R,
      Semiconj Λ (Pi.map fun N : ℕ ↦ quotientNatMap σ N !) σ := by
  -- `Λ x` is the limit along the hyperfilter of lifts of the residues `x N`. Limits are unique and
  -- `M ∣ N !` for large `N`, so `Λ` commutes with every operation that passes to the quotients:
  -- sums, products, constants and `σ`.
  let I (N : ℕ) : Ideal R := span {(N : R)}
  replace hR (x : ℕ → R) :
      ∃! L : R, ∀ M : ℕ, M ≠ 0 → ∀ᶠ N : ℕ in hyperfilter ℕ, mk (I M) (x N) = mk (I M) L := by
    simpa [I, ← eq_zero_iff_dvd, sub_eq_zero] using hR x
  choose Λ hΛ_lim hΛ_uniq using fun x : ∀ N : ℕ, R ⧸ I N ! ↦ hR fun N ↦ (x N).out
  have hΛ_op {F : R → R → R} (G : ∀ M : ℕ, R ⧸ I M → R ⧸ I M → R ⧸ I M)
      (hG : ∀ {M : ℕ}, Semiconj₂ (mk (I M)) F (G M)) (x y : ∀ N : ℕ, R ⧸ I N !) :
      Λ (fun N ↦ G (N !) (x N) (y N)) = F (Λ x) (Λ y) := by
    -- By uniqueness it is enough that `F (Λ x) (Λ y)` is a limit of the lifts, modulo each `M`.
    refine (hΛ_uniq _ (F (Λ x) (Λ y)) fun M hM ↦ ?_).symm
    filter_upwards [hΛ_lim x M hM, hΛ_lim y M hM, hyperfilter_le_atTop (mem_atTop M)] with
      N hx hy hMN
    -- The lift of `G (x N) (y N)` and `F` of the lifts agree modulo `N !`, hence modulo `M`.
    have h_fact : mk (I N !) (G (N !) (x N) (y N)).out = mk (I N !) (F (x N).out (y N).out) := by
      simp [hG.eq]
    have h_dvd : (M : R) ∣ N ! := cast_dvd_cast (dvd_factorial (pos_of_ne_zero hM) hMN)
    calc
      mk (I M) (G (N !) (x N) (y N)).out = mk (I M) (F (x N).out (y N).out) :=
        mk_span_eq_iff_dvd_sub.mpr (h_dvd.trans (mk_span_eq_iff_dvd_sub.mp h_fact))
      _ = mk (I M) (F (Λ x) (Λ y)) := by rw [hG.eq, hx, hy, ← hG.eq]
  -- constants and `σ` are operations that ignore both or the first of their arguments
  have hΛ_const (a : R) : Λ (fun N ↦ mk (I N !) a) = a :=
    hΛ_op (fun M _ _ ↦ mk (I M) a) (fun _ _ ↦ rfl) (x := 0) (y := 0)
  have hΛ_mul (x y : ∀ N : ℕ, R ⧸ I N !) : Λ (x * y) = Λ x * Λ y := hΛ_op _ (map_mul _) x y
  have hΛ_add (x y : ∀ N : ℕ, R ⧸ I N !) : Λ (x + y) = Λ x + Λ y := hΛ_op _ (map_add _) x y
  have hΛ_σ (x : ∀ N : ℕ, R ⧸ I N !) : Λ (fun N ↦ quotientNatMap σ N ! (x N)) = σ (Λ x) :=
    hΛ_op (F := fun _ b ↦ σ b) (fun M _ b ↦ quotientNatMap σ M b) (fun _ _ ↦ rfl)
      (x := 0) (y := x)
  exact ⟨{ toFun := Λ, map_one' := hΛ_const 1, map_mul' := hΛ_mul, map_zero' := hΛ_const 0,
           map_add' := hΛ_add, commutes' := hΛ_const }, hΛ_σ⟩

/-- Each quotient `R ⧸ (N)` of a profinite ring `R` by a natural number `N ≠ 0` is finite. -/
lemma IsProfiniteRing.finite_quotient_natCast (hR : IsProfiniteRing R) {N : ℕ} (hN : N ≠ 0) :
    Finite (R ⧸ span {(N : R)}) := by
  -- A sequence of distinct residues would have a limit, so it would be constant on a set of the
  -- hyperfilter; but it takes each value at most once, and finite sets are not in it.
  refine .of_not_infinite fun h_inf ↦ ?_
  let x : ℕ ↪ R ⧸ span {(N : R)} := h_inf.natEmbedding _
  obtain ⟨L, hL, -⟩ := hR fun n ↦ (x n).out
  have h_ev : ∀ᶠ n : ℕ in hyperfilter ℕ, x n = mk (span {(N : R)}) L := by
    simpa [← eq_zero_iff_dvd, sub_eq_zero] using hL N hN
  exact ((Set.toFinite {mk (span {(N : R)}) L}).preimage_embedding x).notMem_hyperfilter h_ev

/-- If `σ` is tame at level `m`, the map `quotientNatMap σ N` it induces on `R ⧸ (N)` is tame at
the residue of `m`. -/
lemma isTameAtLevel_quotientNatMap (h_tame : IsTameAtLevel σ p m) (N : ℕ) :
    IsTameAtLevel (quotientNatMap σ N) p (mk (span {(N : R)}) m) := by
  have hq : Semiconj (mk (span {(N : R)})) σ (quotientNatMap σ N) := fun _ ↦ rfl
  have h_per (y : R) : IsPeriodicPt σ p y := by
    show σ^[p] y = y
    simp [← RingHom.coe_pow, h_tame.pow_eq_one]
  have hq_pow : quotientNatMap σ N ^ p = 1 :=
    ringHom_ext (RingHom.ext fun y ↦ (h_per y).map hq)
  exact h_tame.of_semiconj _ hq hq_pow

/-- Let `R` be profinite (`New.IsProfiniteRing`) and `σ` tame at level `m`. Then some
`R`-algebra map `Λ` from the families of residues modulo `N !` to `R` carries the maps
`quotientNatMap σ (N !)` to `σ`, and each quotient `R ⧸ (N !)` is finite, with
`quotientNatMap σ (N !)` tame at the residue of `m`. -/
lemma IsTameAtLevel.exists_algHom_semiconj_quotientNatMap (h_tame : IsTameAtLevel σ p m)
    (hR : IsProfiniteRing R) :
    ∃ Λ : (∀ N : ℕ, R ⧸ span {((N ! : ℕ) : R)}) →ₐ[R] R,
      Semiconj Λ (Pi.map fun N : ℕ ↦ quotientNatMap σ N !) σ ∧
      ∀ N : ℕ, Finite (R ⧸ span {((N ! : ℕ) : R)}) ∧
        IsTameAtLevel (quotientNatMap σ N !) p (mk (span {((N ! : ℕ) : R)}) m) := by
  obtain ⟨Λ, hΛ⟩ := hR.exists_algHom_semiconj σ
  exact ⟨Λ, hΛ, fun N ↦
    ⟨hR.finite_quotient_natCast (factorial_ne_zero N), isTameAtLevel_quotientNatMap h_tame _⟩⟩

/-- Galois descent at a prime. Let `σ` be tame at level `m`, meaning `σ m = m`, `σ ^ p = 1` with
`0 < p`, some `e` has `∑ i < p, (σ ^ i) e ≡ 1 mod m`, and for `0 < i < p` every prime ideal modulo
which `σ ^ i` is the identity contains `m`. If `τ` is a `σ`-semilinear map on `V` with `τ^[p] = id`
and `P` is a prime not containing `m`, then some `r ∉ P` multiplies `V` into the span of the vectors
fixed by `τ`. -/
lemma IsTameAtLevel.exists_smul_mem_span_fixedPoints (h_tame : IsTameAtLevel σ p m)
    (τ : V →ₛₗ[σ] V) (hτ : ∀ v : V, τ^[p] v = v) (P : Ideal R) [hP : IsPrime P] (hm : m ∉ P) :
    ∃ r ∉ P, ∀ v : V, r • v ∈ Submodule.span R (fixedPoints τ) := by
  -- Given `v`, put `L w = ∑ z < p, w z • τ^[z] v` for a family `w` of scalars. On an orbit
  -- `w z = (σ ^ z) a` this is `∑ τ^[z] (a • v)`, which `τ` fixes; so `L` sends the span of the
  -- orbits into the span of the fixed vectors. Orbits are closed under products, and each `σ ^ i`
  -- moves some `u i` modulo `P`. So the span contains a `w` with `w 0 ∉ P` and `w z = 0` for
  -- `0 < z < p`, and for it `L w = w 0 • v`.
  have h_move (i : ℕ) (hi : i ∈ Set.Ioo 0 p) : ∃ a : R, (σ ^ i) a - a ∉ P := by
    by_contra! h_triv
    exact hm (h_tame.mem_of_forall_sub_mem hi P h_triv)
  choose! u hu using h_move
  let orbit : R →+* ℕ → R := RingHom.pi fun i : ℕ ↦ σ ^ i
  let w : ℕ → R := ∏ i ∈ Ioo 0 p, ((σ ^ i) (u i) • 1 - orbit (u i))
  have hw_mem : w ∈ Submodule.span R (orbit.range : Set (ℕ → R)) := by
    have h_adjoin : w ∈ adjoin R (orbit.range : Set (ℕ → R)) := prod_mem fun i _ ↦
      sub_mem (Subalgebra.smul_mem _ (one_mem _) _) (subset_adjoin ⟨u i, rfl⟩)
    simpa using (adjoin_eq_span R (orbit.range : Set (ℕ → R))).le h_adjoin
  have hw_zero (z : ℕ) (hz : z ∈ Ioo 0 p) : w z = 0 := by simp [w, orbit, prod_eq_zero hz]
  -- `w 0` is the product of the `(σ ^ i) (u i) - u i`, none of which lies in `P`
  have hw0 : w 0 ∉ P := by
    have h_eval : w 0 = ∏ i ∈ Ioo 0 p, ((σ ^ i) (u i) - u i) := by simp [w, orbit]
    rw [h_eval, hP.prod_mem_iff]
    rintro ⟨i, hi, h_mem⟩
    exact hu i (mem_Ioo.mp hi) h_mem
  refine ⟨w 0, hw0, fun v ↦ ?_⟩
  let L : (ℕ → R) →ₗ[R] V := ∑ z ∈ range p, (LinearMap.proj z).smulRight (τ^[z] v)
  have hL_orbit (a : R) : L (orbit a) ∈ fixedPoints τ := by
    have h_period : (σ ^ p) a • τ^[p] v = (σ ^ 0) a • τ^[0] v := by
      rw [h_tame.pow_eq_one, hτ, pow_zero, iterate_zero_apply]
    have h_succ (z : ℕ) : (σ ^ (z + 1)) a • τ^[z + 1] v = τ ((σ ^ z) a • τ^[z] v) := by
      simp only [map_smulₛₗ, RingHom.coe_pow, iterate_succ_apply']
    simp only [L, LinearMap.sum_apply]
    exact fixed_sum (τ : V →+ V) (fun z ↦ (σ ^ z) a • τ^[z] v) h_period h_succ
  have hL_w : L w = w 0 • v := by
    rw [LinearMap.sum_apply, sum_eq_single_of_mem 0 (mem_range.mpr h_tame.pos)]
    · simp
    · intro z hz hz_ne
      simp [hw_zero z (mem_Ioo.mpr ⟨pos_of_ne_zero hz_ne, mem_range.mp hz⟩)]
  have h_le : (Submodule.span R (orbit.range : Set (ℕ → R))).map L ≤ .span R (fixedPoints τ) :=
    (L.map_span_le _ _).mpr <| by
      rintro _ ⟨a, rfl⟩
      exact Submodule.subset_span (hL_orbit a)
  exact h_le ⟨w, hw_mem, hL_w⟩

/-! ### Hilbert 90 and norms at level `m` -/

/-- Let `R` be Artinian, `σ` tame at level `m`, `d ≡ 1 mod m`, and let the ideal `M` contain every
`(σ ^ i) d`. Then some `σ`-fixed multiple `N` of `m` is `≡ 1 mod M` and lies in each prime that
does not contain `d`. -/
lemma IsTameAtLevel.exists_fixed_separating (h_tame : IsTameAtLevel σ p m)
    (hart : IsArtinianRing R) {d : R} (hd : m ∣ 1 - d) {M : Ideal R}
    (hM : ∀ i : ℕ, (σ ^ i) d ∈ M) :
    ∃ N : R,
      σ N = N ∧
      m ∣ N ∧
      Ideal.Quotient.mk M N = 1 ∧
      ∀ P : Ideal R, P.IsPrime → d ∉ P → N ∈ P := by
  -- With `d ^ (l + 1) * y = d ^ l`, every prime contains `d` or `1 - d * y`. Take for `N` the norm
  -- of `a = (1 - d) * (1 - d * y)`.
  obtain ⟨l, y, hy⟩ := hart.exists_pow_succ_smul_dvd d (1 : R)
  have hy_mul : d ^ (l + 1) * y = d ^ l := by simpa [smul_eq_mul] using hy
  let a : R := (1 - d) * (1 - d * y)
  have ha_dvd : a ∣ ∏ i ∈ range p, (σ ^ i) a := dvd_prod_of_mem _ (mem_range.mpr h_tame.pos)
  -- each factor `(σ ^ i) a` is `≡ 1 mod M`, because `(σ ^ i) d ∈ M`
  have h_one : Ideal.Quotient.mk M (∏ i ∈ range p, (σ ^ i) a) = 1 := by
    rw [map_prod]
    exact prod_eq_one fun i _ ↦ by simp [a, -RingHom.coe_pow, eq_zero_iff_mem.mpr (hM i)]
  -- `d ^ l * a = 0`, so a prime that does not contain `d` contains `a`, hence the norm
  have h_zero : d ^ l * a = 0 := by
    calc d ^ l * a = (1 - d) * (d ^ l - d ^ (l + 1) * y) := by simp only [a]; ring
      _ = 0 := by rw [hy_mul, sub_self, mul_zero]
  refine ⟨∏ i ∈ range p, (σ ^ i) a, isFixedPt_prod_range_pow_apply h_tame.pow_eq_one,
    (hd.mul_right _).trans ha_dvd, h_one, fun P hP hdP ↦ ?_⟩
  have ha_mem : a ∈ P :=
    (hP.mem_or_mem_of_mul_eq_zero h_zero).resolve_left (P.primeCompl.pow_mem hdP l)
  exact P.mem_of_dvd ha_dvd ha_mem

/-- Let `σ` be tame at level `m`: `σ m = m`, `σ ^ p = 1` with `0 < p`, some `e` has trace
`∑ i < p, (σ ^ i) e ≡ 1 mod m`, and for `0 < i < p` every prime modulo which `σ ^ i` is the identity
contains `m`. Let `τ v = c * σ v` be a `σ`-semilinear map of period `p` on `n × n` matrices over
`R`, and let `P` be a prime not containing `m`. Then some `τ`-fixed matrix has determinant outside
`P`. -/
lemma IsTameAtLevel.exists_fixed_det_notMem (h_tame : IsTameAtLevel σ p m) {c : Matrix n n R}
    {τ : Matrix n n R →ₛₗ[σ] Matrix n n R}
    (hτ : ∀ v : Matrix n n R, τ v = c * v.map σ) (hτ_period : ∀ v : Matrix n n R, τ^[p] v = v)
    (P : Ideal R) [P.IsPrime] (hm : m ∉ P) : ∃ v : Matrix n n R, τ v = v ∧ v.det ∉ P := by
  -- `r • 1` is a combination of fixed matrices `G i`, with `r ∉ P`. Expand its determinant, a power
  -- of `r`, by columns. As `τ` acts column by column, a matrix whose columns are taken from the
  -- `G i` is fixed, and one of these has determinant outside `P`.
  by_contra! h_all
  obtain ⟨r, hr, h_span⟩ := h_tame.exists_smul_mem_span_fixedPoints τ hτ_period P hm
  obtain ⟨k, s, G, hG⟩ : ∃ (k : ℕ) (s : Fin k → R) (G : Fin k → fixedPoints τ),
      ∑ i : Fin k, s i • (G i : Matrix n n R) = r • 1 :=
    Submodule.mem_span_set'.mp (h_span 1)
  have h_det : (∑ i, s i • (G i).val)ᵀ.det ∈ P := by
    -- The rows of the transpose are sums, so the multilinear `det` expands into a sum over the
    -- choices `f j` of one summand `s (f j) • (G (f j))ᵀ j` for each row `j`.
    have h_rows : (∑ i, s i • (G i).val)ᵀ = fun j : n ↦ ∑ i, s i • (G i).valᵀ j :=
      funext₂ fun j l ↦ by simp [Matrix.sum_apply, Finset.sum_apply]
    rw [h_rows]
    change detRowAlternating (fun j : n ↦ ∑ i, s i • (G i).valᵀ j) ∈ P
    rw [← AlternatingMap.coe_multilinearMap, MultilinearMap.map_sum]
    refine sum_mem fun f _ ↦ ?_
    rw [MultilinearMap.map_smul_univ]
    refine P.smul_mem _ ?_
    have h_fixed : τ (of fun i j : n ↦ (G (f j)).val i j) = of fun i j : n ↦ (G (f j)).val i j :=
      (hτ _).trans <| ext fun i j ↦ congrFun₂ ((hτ _).symm.trans (G (f j)).prop) i j
    have h_mem : (of fun (i j) ↦ (G (f j) : Matrix n n R) i j).det ∈ P := h_all _ h_fixed
    rwa [← det_transpose] at h_mem
  -- but the determinant of `r • 1` is a power of `r`, which lies outside `P`
  have h_pow : r ^ Fintype.card n ∈ P := by simpa [hG] using h_det
  exact P.primeCompl.pow_mem hr (Fintype.card n) h_pow

/-- Let `σ` be tame at level `m`: `σ m = m`, `σ ^ p = 1` with `0 < p`, some `e` has trace
`∑ i < p, (σ ^ i) e ≡ 1 mod m`, and for `0 < i < p` every prime modulo which `σ ^ i` is the identity
contains `m`. Let `τ v = c * σ v` be a `σ`-semilinear map on `n × n` matrices over `R`, where
`c = 1 + m • Y` and `τ^[p]` is the identity. Then some `τ`-fixed matrix is `≡ 1 mod m`, that is, of
the form `1 + m • W`. -/
lemma IsTameAtLevel.exists_fixed_eq_one_add_smul (h_tame : IsTameAtLevel σ p m)
    {c Y : Matrix n n R} (hY : c = 1 + m • Y) {τ : Matrix n n R →ₛₗ[σ] Matrix n n R}
    (hτ : ∀ v : Matrix n n R, τ v = c * v.map σ) (hτ_period : ∀ v : Matrix n n R, τ^[p] v = v) :
    ∃ g : Matrix n n R, τ g = g ∧ ∃ W : Matrix n n R, g = 1 + m • W := by
  -- Average `e • 1` over the orbit of `τ`, where `e` has trace `1 + m * w`.
  obtain ⟨e, w, he⟩ := h_tame.exists_dvd_sum_sub_one
  -- `τ` maps `1 + m • v` to `1 + m • (Y + τ v)`, so `τ^[i] 1 = 1 + m • Z i`
  have h_step (v : Matrix n n R) : τ (1 + m • v) = 1 + m • (Y + τ v) := by
    simp [hτ, hY, Matrix.map_add, Matrix.map_smul, h_tame.apply_eq_self, mul_add, add_mul,
      smul_add, add_assoc]
  let Z (i : ℕ) : Matrix n n R := (fun v : Matrix n n R ↦ Y + τ v)^[i] 0
  have hZ (i : ℕ) : τ^[i] 1 = 1 + m • Z i := by
    induction i with
    | zero => simp [Z]
    | succ i ih => simp only [iterate_succ_apply', ih, h_step, Z]
  -- `τ^[i]` is `σ ^ i`-semilinear
  have h_smul (i : ℕ) (a : R) (v : Matrix n n R) : τ^[i] (a • v) = (σ ^ i) a • τ^[i] v := by
    induction i with
    | zero => simp
    | succ i ih => simp [iterate_succ_apply', ih, -iterate_succ]
  have h_fixed : τ (∑ i ∈ range p, τ^[i] (e • 1)) = ∑ i ∈ range p, τ^[i] (e • 1) :=
    fixed_sum τ.toAddMonoidHom (fun i ↦ τ^[i] (e • 1)) (hτ_period (e • 1))
      fun i ↦ iterate_succ_apply' τ i (e • 1)
  refine ⟨_, h_fixed, w • 1 + ∑ i ∈ range p, (σ ^ i) e • Z i, ?_⟩
  calc
    ∑ i ∈ range p, τ^[i] (e • 1) = ∑ i ∈ range p, (σ ^ i) e • (1 + m • Z i) := by
      simp only [h_smul, hZ]
    _ = (∑ i ∈ range p, (σ ^ i) e) • 1 + m • ∑ i ∈ range p, (σ ^ i) e • Z i := by
      simp only [smul_add, sum_add_distrib, sum_smul, smul_sum, smul_comm m]
    _ = 1 + m • (w • 1 + ∑ i ∈ range p, (σ ^ i) e • Z i) := by
      rw [eq_add_of_sub_eq' he]
      simp [add_smul, mul_smul, add_assoc]

/-- Hilbert 90 for `GL n` at level `m` over an Artinian ring `R`, the main case of
`New.IsTameAtLevel.hilbert90_gl`. Let `σ` be tame at level `m`, meaning `σ m = m`, `σ ^ p = 1` with
`0 < p`, some `e` has `∑ i < p, (σ ^ i) e ≡ 1 mod m`, and for `0 < i < p` every prime ideal modulo
which `σ ^ i` is the identity contains `m`. If `c = 1 + m • Y` is invertible with
`c · σ c ⋯ σ^(p-1) c = 1` (`σ` applied entrywise), then `c · σ k = k` for an invertible
`k = 1 + m • W`. -/
lemma IsTameAtLevel.hilbert90_gl_of_isArtinianRing (h_tame : IsTameAtLevel σ p m)
    (hart : IsArtinianRing R) (c : GL n R) {Y : Matrix n n R} (hY : c.val = 1 + m • Y)
    (hc : twistedNorm (GeneralLinearGroup.map σ) p c = 1) :
    ∃ k : GL n R, ∃ W : Matrix n n R, c * k.val.map σ = k ∧ k.val = 1 + m • W := by
  -- We look for an invertible fixed point `≡ 1 mod m` of `τ v = c * σ v`. Among the fixed points
  -- `≡ 1 mod m` take `g` with a maximal set of primes not containing `det g`. If `det g` were not a
  -- unit, a repair at a maximal ideal containing it would enlarge that set.
  let τ : Matrix n n R →ₛₗ[σ] Matrix n n R := .mulLeft R c.val ∘ₛₗ σ.toSemilinearMap.mapMatrix
  have hτ_apply (v : Matrix n n R) : τ v = c * v.map σ := rfl
  have hτ (i : ℕ) (v : Matrix n n R) :
      τ^[i] v = twistedNorm (GeneralLinearGroup.map σ) i c * v.map (σ ^ i) := by
    induction i with
    | zero => simp [twistedNorm]
    | succ i ih =>
      rw [iterate_succ_apply', ih, hτ_apply]
      simp [twistedNorm_succ', Matrix.map_mul, Matrix.map_map, mul_assoc,
        (Function.Commute.self_iterate σ i).comp_eq]
  have hτ_period (v : Matrix n n R) : τ^[p] v = v := by simp [hτ, hc, h_tame.pow_eq_one]
  obtain ⟨g, ⟨hg, W, hW⟩, hmax⟩ := exists_maximalFor_of_wellFoundedGT
    (fun g ↦ τ g = g ∧ ∃ W : Matrix n n R, g = 1 + m • W) (fun g ↦ PrimeSpectrum.basicOpen g.det)
    (h_tame.exists_fixed_eq_one_add_smul hY hτ_apply hτ_period)
  suffices h_unit : IsUnit g.det from ⟨.mk'' g h_unit, W, hg, hW⟩
  by_contra h_nonunit
  obtain ⟨M, hM, hgM⟩ := exists_max_ideal_of_mem_nonunits h_nonunit
  -- As `g` is fixed, `det g` is a unit times each `(σ ^ i) (det g)`, so these lie in `M` too.
  have h_conj (i : ℕ) : (σ ^ i) g.det ∈ M := by
    have h_det : g.det = (twistedNorm (GeneralLinearGroup.map σ) i c).val.det * (σ ^ i) g.det := by
      conv_lhs => rw [← iterate_fixed hg i, hτ, det_mul]
      rw [RingHom.map_det, RingHom.mapMatrix_apply]
    have h_unit : IsUnit (twistedNorm (GeneralLinearGroup.map σ) i c).val.det := by simp
    rwa [h_det, M.unit_mul_mem_iff_mem h_unit] at hgM
  have hm_dvd : m ∣ 1 - g.det := by simp [hW, ← eq_zero_iff_dvd, det_one_add_smul m]
  obtain ⟨N, hN_fixed, ⟨z, hz⟩, hN_one, hN_mem⟩ :
      ∃ N : R, σ N = N ∧ m ∣ N ∧ Ideal.Quotient.mk M N = 1 ∧
        ∀ P : Ideal R, P.IsPrime → g.det ∉ P → N ∈ P :=
    h_tame.exists_fixed_separating hart hm_dvd h_conj
  -- `m ∉ M`, because `m ∣ N` and `N ≡ 1 mod M`
  have hmM : m ∉ M := fun hm_mem ↦ by
    have hN_mem_M : N ∈ M := by simpa [hz] using M.mul_mem_right z hm_mem
    exact hM.ne_top <| (eq_top_iff_one M).mpr <| by
      simp [← eq_zero_iff_mem, hN_one] at hN_mem_M
  obtain ⟨v, hv, hvM⟩ := h_tame.exists_fixed_det_notMem hτ_apply hτ_period M hmM
  -- Repair: `g - N • (g - v)` is fixed and `≡ 1 mod m`; it is `≡ g` at the primes not containing
  -- `det g` and `≡ v` at `M`. This contradicts the maximality of `g`.
  have h_fixed : τ (g - N • (g - v)) = g - N • (g - v) := by simp [hg, hv, hN_fixed]
  have h_cong : g - N • (g - v) = 1 + m • (W - z • (g - v)) := by
    rw [hz, mul_smul, smul_sub m, ← add_sub_assoc, ← hW]
  have h_le : PrimeSpectrum.basicOpen g.det ≤ PrimeSpectrum.basicOpen (g - N • (g - v)).det := by
    rintro ⟨P, hP⟩ hgP
    have hN_zero : mk P N = 0 := eq_zero_iff_mem.mpr (hN_mem P hP hgP)
    simpa [← eq_zero_iff_mem, RingHom.map_det, g.map_sub, hN_zero, map_smul'] using hgP
  have h_mem : ⟨M, hM.isPrime⟩ ∈ PrimeSpectrum.basicOpen (g - N • (g - v)).det := by
    simpa [← eq_zero_iff_mem, RingHom.map_det, g.map_sub, hN_one, map_smul'] using hvM
  exact hmax ⟨h_fixed, _, h_cong⟩ h_le h_mem hgM

/-- Hilbert 90 for `GL n` at level `m`. Let `R` be Artinian or profinite, and let `σ` be tame at
level `m`, meaning `σ m = m`, `σ ^ p = 1` with `0 < p`, some `e` has `∑ i < p, (σ ^ i) e ≡ 1 mod m`,
and for `0 < i < p` every prime ideal modulo which `σ ^ i` is the identity contains `m`. If
`c = 1 + m • Y` is invertible with `c · σ c ⋯ σ^(p-1) c = 1` (`σ` applied entrywise), then
`c = k · (σ k)⁻¹`, written `c · σ k = k`, for an invertible `k = 1 + m • W`. -/
lemma IsTameAtLevel.hilbert90_gl (h_tame : IsTameAtLevel σ p m)
    (hR : IsArtinianRing R ∨ IsProfiniteRing R) (c : GL n R) {Y : Matrix n n R}
    (hY : c.val = 1 + m • Y) (hc : twistedNorm (GeneralLinearGroup.map σ) p c = 1) :
    ∃ k : GL n R, ∃ W : Matrix n n R, c * k.val.map σ = k ∧ k.val = 1 + m • W := by
  rcases hR with hart | hR
  · exact h_tame.hilbert90_gl_of_isArtinianRing hart c hY hc
  -- Profinite case: solve in each finite quotient `R ⧸ N !` and apply the limit map entrywise.
  let q (N : ℕ) : R ⧸ span {(N : R)} →+* R ⧸ span {(N : R)} := quotientNatMap σ N
  have h_lim : ∃ Λ : (∀ N : ℕ, R ⧸ span {(N ! : R)}) →ₐ[R] R,
      Semiconj Λ (Pi.map fun N : ℕ ↦ q N !) σ ∧
      ∀ N : ℕ, Finite (R ⧸ span {(N ! : R)}) ∧ IsTameAtLevel (q N !) p m :=
    h_tame.exists_algHom_semiconj_quotientNatMap hR
  choose Λ hΛ hfin htame using h_lim
  let π (N : ℕ) : R →+* R ⧸ span {(N ! : R)} := mk (span {(N ! : R)})
  have hY_map (N : ℕ) : (GeneralLinearGroup.map (π N) c).val = 1 + π N m • Y.map (π N) := by
    ext
    simp_all [one_apply]
  -- reduction modulo `N !` turns `σ` into `q N !`, so it keeps the twisted norm `1`
  have h_comm (N : ℕ) (δ : GL n R) : GeneralLinearGroup.map (π N) (GeneralLinearGroup.map σ δ) =
      GeneralLinearGroup.map (q N !) (GeneralLinearGroup.map (π N) δ) :=
    GeneralLinearGroup.ext fun _ _ ↦ rfl
  have hc_map (N : ℕ) :
      twistedNorm (GeneralLinearGroup.map (q N !)) p (GeneralLinearGroup.map (π N) c) = 1 := by
    rw [← map_twistedNorm _ (h_comm N), hc, map_one]
  choose k W hk hW using fun N ↦
    (htame N).hilbert90_gl_of_isArtinianRing inferInstance _ (hY_map N) (hc_map N)
  -- `L` is the `R`-algebra map from families of matrices over the quotients to matrices over `R`
  let L : (∀ N : ℕ, Matrix n n (R ⧸ span {(N ! : R)})) →ₐ[R] Matrix n n R :=
    Λ.mapMatrix.comp (piAlgEquiv (n := n) R).symm.toAlgHom
  refine ⟨(piUnits.symm k).map L, L W, ?_, ?_⟩
  · -- apply `L` to the equations `hk`: `L` fixes the constant `c` and commutes with `σ`
    have h_const : L (fun N ↦ (GeneralLinearGroup.map (π N) c).val) = c :=
      ext fun i j ↦ Λ.commutes (c i j)
    have h_σ : L (fun N ↦ (k N).val.map (q N !)) = (L fun N ↦ (k N).val).map σ :=
      ext fun i j ↦ hΛ _
    calc (c : Matrix n n R) * (L fun N ↦ (k N).val).map σ
        = L ((fun N ↦ (GeneralLinearGroup.map (π N) c).val) * fun N ↦ (k N).val.map (q N !)) := by
          rw [map_mul, h_const, h_σ]
      _ = L fun N ↦ (k N).val := congrArg L (funext hk)
  · -- apply `L` to the congruences `hW`
    calc _ = L (fun N ↦ (k N : Matrix n n (R ⧸ span {(N ! : R)}))) := rfl
      _ = L (1 + m • W) := congrArg L (funext hW)
      _ = 1 + m • L W := by rw [map_add, map_one, map_smul]

/-- Hilbert 90 for units at level `m`: let the commutative ring `R` be Artinian or profinite
(`IsProfiniteRing`: every sequence has a unique limit along the hyperfilter for the topology of the
ideals `(M)`). Let `σ` be tame at level `m` (`IsTameAtLevel σ p m`: `σ m = m`, `0 < p`, `σ ^ p = 1`,
some `e` has trace `∑ i < p, (σ ^ i) e ≡ 1 mod m`, and for `0 < i < p` every prime ideal modulo
which `σ ^ i` is the identity contains `m`). Then every unit `x ≡ 1 mod m` of norm
`x · σ x ⋯ σ^(p-1) x = 1` is `g / σ g`, i.e. `x * σ g = g`, for a unit `g ≡ 1 mod m`. -/
lemma IsTameAtLevel.hilbert90_unit (h_tame : IsTameAtLevel σ p m)
    (hR : IsArtinianRing R ∨ IsProfiniteRing R) (hx : IsUnit x) (hx_one : m ∣ x - 1)
    (hx_norm : ∏ i ∈ range p, (σ ^ i) x = 1) :
    ∃ g : Rˣ, m ∣ g - 1 ∧ x * σ g = g := by
  -- apply `hilbert90_gl` to the `1 × 1` matrix `x` and take the determinant of the solution
  obtain ⟨y, hy⟩ : ∃ y : R, x - 1 = m * y := hx_one
  let c : GL Unit R := diagGL fun _ : Unit ↦ hx.unit
  have hc_val : c.val = 1 + m • of fun _ _ ↦ y := by
    ext i j
    simpa [c] using eq_add_of_sub_eq' hy
  have hc_norm : twistedNorm (GeneralLinearGroup.map σ) p c = 1 := by aesop
  obtain ⟨k, W, hk, hW⟩ := h_tame.hilbert90_gl hR c hc_val hc_norm
  -- `k` is a `1 × 1` matrix, so its determinant is its only entry
  refine ⟨k.det, ?_, ?_⟩
  · have h_det : (k.det : R) = 1 + m * W () () := by simp [hW]
    rw [h_det, add_sub_cancel_left]
    exact dvd_mul_right m _
  · have h_entry : (c.val * k.val.map σ) () () = k.val () () := by rw [hk]
    simpa [c] using h_entry

/-- The case of `New.IsTameAtLevel.exists_prod_range_pow_apply_eq` where `R` is finite. Let `σ` be
tame at level `m`, meaning `σ m = m`, `σ ^ p = 1` with `0 < p`, some `e` has
`∑ i < p, (σ ^ i) e ≡ 1 mod m`, and for `0 < i < p` every prime ideal modulo which `σ ^ i` is the
identity contains `m`. Then every `σ`-fixed unit `x ≡ 1 mod m` is the norm `∏ i < p, (σ ^ i) z` of a
unit `z` with `z ≡ 1 mod m` and `z⁻¹ ≡ 1 mod m`. -/
lemma IsTameAtLevel.exists_norm_of_finite (h_tame : IsTameAtLevel σ p m) [Finite R] (hx : IsUnit x)
    (hσx : σ x = x) (hx_one : m ∣ x - 1) :
    ∃ z : Rˣ, m ∣ z - 1 ∧ m ∣ z⁻¹ - 1 ∧ ∏ i ∈ range p, (σ ^ i) z = x := by
  -- Count in the group `H` of units `≡ 1 mod m`, on which `σ ^ i` acts as `s i`. Norms are fixed,
  -- and by Hilbert 90 there are at least as many norms as fixed elements.
  have hσ : σ ^ p = 1 := h_tame.pow_eq_one
  let H : Subgroup Rˣ :=
    ((mk (span {m})).toMonoidHom.comp (Units.coeHom R)).ker.copy {x | m ∣ (x : R) - 1}
      (by simp [Set.ext_iff, ← eq_zero_iff_dvd, sub_eq_zero])
  -- each `σ ^ i` maps `H` to itself, as `σ m = m`
  have h_stable (i : ℕ) :
      Set.MapsTo (Units.map ((σ ^ i : R →+* R) : R →* R)) (H : Set Rˣ) (H : Set Rˣ) := by
    intro y hy
    have h_dvd : (σ ^ i) m ∣ (σ ^ i) ((y : R) - 1) := map_dvd (σ ^ i) hy
    show m ∣ ((Units.map ↑(σ ^ i) y : Rˣ) : R) - 1
    simpa [iterate_fixed h_tame.apply_eq_self] using h_dvd
  let s (i : ℕ) : H →* H := (Units.map ↑(σ ^ i)).restrict (h_stable i)
  let norm : H →* H := (range p).prod s
  let cob : H →* H := s 0 / s 1
  have h_s_coe (i : ℕ) (z : H) : ((s i z : Rˣ) : R) = (σ ^ i) ((z : Rˣ) : R) := rfl
  have h_norm_coe (z : H) : ((norm z : Rˣ) : R) = ∏ i ∈ range p, (σ ^ i) ((z : Rˣ) : R) := by
    simp [norm, h_s_coe]
  -- Norms are fixed by `σ`, and the kernel of `cob : z ↦ z / σ z` is the group of fixed elements.
  have h_range : norm.range ≤ cob.ker := by
    rintro _ ⟨z, rfl⟩
    apply div_eq_one_of_eq
    ext
    -- both sides are the norm of `z`, which `σ` fixes
    simpa [h_s_coe, h_norm_coe] using (isFixedPt_prod_range_pow_apply hσ
      (x := ((z : Rˣ) : R))).eq.symm
  -- Hilbert 90: elements of norm one are coboundaries.
  have h_ker : norm.ker ≤ cob.range := by
    intro u hu
    have hu_norm : ∏ i ∈ range p, (σ ^ i) ((u : Rˣ) : R) = 1 := by
      rw [← h_norm_coe, MonoidHom.mem_ker.mp hu]
      rfl
    obtain ⟨g, hg, hgu⟩ :=
      h_tame.hilbert90_unit (.inl inferInstance) (u : Rˣ).isUnit u.prop hu_norm
    exact ⟨⟨g, hg⟩, div_eq_of_eq_mul'' (Subtype.ext (Units.ext hgu.symm))⟩
  -- Hence there are at least as many norms as fixed elements.
  have h_card : Nat.card cob.ker ≤ Nat.card norm.range :=
    calc
      Nat.card cob.ker = cob.range.index := index_range.symm
      _ ≤ norm.ker.index := index_antitone h_ker
      _ = Nat.card norm.range := index_ker norm
  have hx_fixed : (⟨hx.unit, hx_one⟩ : H) ∈ cob.ker :=
    div_eq_one_of_eq (Subtype.ext (Units.ext hσx.symm))
  obtain ⟨z, hz⟩ : ∃ z : H, norm z = ⟨hx.unit, hx_one⟩ :=
    (eq_of_le_of_card_ge h_range h_card).ge hx_fixed
  refine ⟨z, z.prop, z⁻¹.prop, ?_⟩
  rw [← h_norm_coe, hz]
  exact hx.unit_spec

/-- Norms for a tame action at level `m`, meaning that `σ m = m`, `σ ^ p = 1` with `0 < p`, some `e`
has trace `∑ i < p, (σ ^ i) e ≡ 1 mod m`, and for `0 < i < p` every prime modulo which `σ ^ i` is
the identity contains `m`. If the commutative ring `R` is finite or profinite, every `σ`-fixed unit
`x ≡ 1 mod m` is the norm `z · σ z ⋯ σ^(p-1) z` of a unit `z` with `z ≡ 1` and `z⁻¹ ≡ 1 mod m`. -/
lemma IsTameAtLevel.exists_prod_range_pow_apply_eq (h_tame : IsTameAtLevel σ p m)
    (hR : Finite R ∨ IsProfiniteRing R) (hx : IsUnit x) (hσx : σ x = x) (hx_one : m ∣ x - 1) :
    ∃ z : Rˣ, m ∣ z - 1 ∧ m ∣ z⁻¹ - 1 ∧ ∏ i ∈ range p, (σ ^ i) z = x := by
  rcases hR with hfin | hR
  · exact h_tame.exists_norm_of_finite hx hσx hx_one
  -- Profinite case: solve in each finite quotient `R ⧸ N !` and apply the limit map `Λ`.
  let q (N : ℕ) : R ⧸ span {(N : R)} →+* R ⧸ span {(N : R)} := quotientNatMap σ N
  obtain ⟨Λ, hΛ, h_quotient⟩ : ∃ Λ : (∀ N : ℕ, R ⧸ span {(N ! : R)}) →ₐ[R] R,
      Semiconj Λ (Pi.map fun N : ℕ ↦ q N !) σ ∧
      ∀ N : ℕ, Finite (R ⧸ span {(N ! : R)}) ∧ IsTameAtLevel (q N !) p m :=
    h_tame.exists_algHom_semiconj_quotientNatMap hR
  choose h_finite h_tame_quotient using h_quotient
  have hx_fixed (N : ℕ) : q N ! (mk _ x) = mk _ x := by rw [quotientNatMap_mk, hσx]
  choose z hz hz_inv hz_norm using fun N ↦
    (h_tame_quotient N).exists_norm_of_finite (hx.map _) (hx_fixed N) (map_dvd _ hx_one)
  -- `Λ` keeps congruences modulo `m`
  have h_cong (y : ∀ N : ℕ, R ⧸ span {(N ! : R)})
      (hy : ∀ N : ℕ, mk (span {(N ! : R)}) m ∣ y N - 1) : m ∣ Λ y - 1 := by
    simpa using map_dvd Λ (pi_dvd_iff.mpr hy : algebraMap R _ m ∣ y - 1)
  use (piUnits.symm z).map Λ, h_cong _ hz, h_cong _ hz_inv
  -- `Λ` intertwines the powers of `σ`, is multiplicative and sends the residues of `x` to `x`
  have h_iter (i : ℕ) (y : ∀ N : ℕ, R ⧸ span {(N ! : R)}) :
      (σ ^ i) (Λ y) = Λ (fun N ↦ (q N ! ^ i) (y N)) := by
    rw [RingHom.coe_pow, ← (hΛ.iterate_right i).eq y, Pi.map_iterate]
    rfl
  have h_norms : Λ (fun N ↦ ∏ i ∈ range p, (q N ! ^ i) (z N : R ⧸ span {(N ! : R)})) = x :=
    (congrArg Λ (funext hz_norm)).trans (Λ.commutes x)
  calc ∏ i ∈ range p, (σ ^ i) (Λ fun N ↦ (z N : R ⧸ span {(N ! : R)}))
      = ∏ i ∈ range p, Λ (fun N ↦ (q N ! ^ i) (z N : R ⧸ span {(N ! : R)})) :=
        prod_congr rfl fun i _ ↦ h_iter i _
    _ = x := by rw [← map_prod, prod_fn, h_norms]

end New

end TameDescent
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.Hilbert90.UnitaryGroups
attribute [-instance] _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.U end GRHReadable.New.U
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Hilbert 90 for unitary groups over profinite rings and for finite ideles

This file proves Hilbert 90 for the unitary group over a profinite ring, with a congruence modulo
`m`. On the way it constructs fixed units in `O[X]/Q`
(`New.exists_fixed_isUnit_pow_mul_one_add_mul_eq_pow`) and orthonormal frames fixed by `τ` for
invertible hermitian matrices (`New.exists_fixed_orthonormal_frame`). It also proves Hilbert 90 for
the finite ideles of `L`, for an automorphism `σ` of `L/K` acting through `New.adeleMap`. This
follows from Galois descent for the semilinear map `x ↦ u * σ x`, together with the fact that two of
its fixed points have a common divisor that is again fixed.

The main results `New.exists_fixed_orthonormal_frame` and `New.unitary_hilbert90_at_level` share
these hypotheses: `New.IsProfiniteRing O` (`O` is profinite); `New.IsTameAtLevel τ p 0`, which says
that `τ ^ p = 1`, `0 < p` and some element has trace `1`; `τ` commutes with `star` and fixes `c`,
and `c - star c` is a unit.

The lemmas before them concern the polynomial `X * (-w) ^ k`, for an inverse `w` of `1 + m X` modulo
`Q`, and endomorphisms of `O[X]/Q`; they state their own hypotheses.

## Main definitions and results

* `New.unitary_hilbert90_at_level`: Hilbert 90 for the unitary group, with a congruence modulo `m`.
* `New.hilbert90_finite_idele`: Hilbert 90 for the finite ideles, for an automorphism of `L/K`.

Notions from other files:
* `New.IsTameAtLevel σ p m`: `σ ^ p = 1` with `0 < p`, `σ m = m`, some element has trace `1` modulo
  `m`, and no `σ ^ i` with `0 < i < p` is trivial modulo a prime not containing `m`.
* `New.IsProfiniteRing R`: every sequence has a unique limit modulo each natural number `M ≠ 0`,
  along the hyperfilter.

## Relation to the literature

Known; see `Lib.GaloisRep.Hilbert90.TameActions` for sources.
-/

/-!
## Hilbert 90 for unitary groups over profinite rings
-/

section UnitaryHilbert90

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Polynomial _root_.AdjoinRoot _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Ideal _root_.Ideal _root_.GRHReadable.New.U _root_.RingHom

namespace New

variable {O n : Type*} [CommRing O] [Fintype n] [DecidableEq n] [StarRing O] {τ : O →+* O} {p : ℕ}

omit [StarRing O] in
/-- Let `g` be a ring endomorphism of `O` and `s` a polynomial such that `Q` divides
`(Q.map g).comp s`. Then `q ↦ (q.map g).comp s` passes to a ring endomorphism `θ` of `O[X]/Q`. -/
lemma exists_adjoinRoot_map_comp {Q : O[X]} (g : O →+* O) (s : O[X]) (hs : Q ∣ (Q.map g).comp s) :
    ∃ θ : AdjoinRoot Q →+* AdjoinRoot Q, ∀ q : O[X],
      θ (AdjoinRoot.mk Q q) = AdjoinRoot.mk Q ((q.map g).comp s) := by
  have h_le : span {Q} ≤ (span {Q}).comap (s.compRingHom.comp (mapRingHom g)) := by
    simpa [mem_span_singleton] using hs
  exact ⟨quotientMap _ _ h_le, fun q ↦ quotientMap_mk⟩

omit [StarRing O] in
/-- If `w` inverts `1 + m X` modulo `Q`, that is `a * Q + w * (1 + m X) = 1`, and `k ≤ 1`, then at
a root `B` of `Q` in an `O`-algebra `A`, any `C` with `C * (1 + m B) ^ k = (-1) ^ k * B` is the
value of `X * (-w) ^ k` at `B`. -/
lemma aeval_X_mul_neg_pow_eq_of_mul_one_add_smul_pow_eq {A : Type*} [Ring A] [Algebra O A]
    {m : O} {Q a w : O[X]} (hw₀ : a * Q + w * (1 + m • X) = 1) {k : ℕ} (hk : k ≤ 1) {B C : A}
    (hB : Q.aeval B = 0) (hC : C * (1 + m • B) ^ k = (-1) ^ k * B) :
    (X * (-w) ^ k).aeval B = C := by
  rw [mul_comm w] at hw₀
  have h_inv : (1 + m • B) * aeval B w = 1 := by simpa [hB] using congrArg (aeval B) hw₀
  interval_cases k
  · simpa using hC.symm
  · calc (X * (-w) ^ 1).aeval B = (-1) ^ 1 * B * aeval B w := by simp
      _ = C * ((1 + m • B) ^ 1 * aeval B w) := by rw [← hC, mul_assoc]
      _ = C := by rw [pow_one, h_inv, mul_one]

omit [StarRing O] in
/-- If `θ` acts on `O[X]/Q` by applying `τ` to the coefficients, then its `i`-th iterate applies
`τ ^ i`. -/
lemma iterate_mk_eq_mk_map_pow {Q : O[X]} {θ : AdjoinRoot Q →+* AdjoinRoot Q}
    (hθ : ∀ q : O[X], θ (mk Q q) = mk Q (q.map τ)) (i : ℕ) (q : O[X]) :
    θ^[i] (mk Q q) = mk Q (q.map (τ ^ i)) := by
  induction i generalizing q with
  | zero => simp [RingHom.one_def]
  | succ i ih => simp [hθ, ih, Polynomial.map_map, pow_succ, RingHom.mul_def]

omit [StarRing O] in
/-- If `θ` acts on `O[X]/Q` by applying `τ` to the coefficients and `τ` is tame at level `x`
(`New.IsTameAtLevel`), then `θ` is tame at level `x`, viewed as a constant of `O[X]/Q`. -/
lemma isTameAtLevel_adjoinRoot_of_forall_mk_eq_mk_map {Q : O[X]}
    {θ : AdjoinRoot Q →+* AdjoinRoot Q} (hθ : ∀ q : O[X], θ (mk Q q) = mk Q (q.map τ)) {x : O}
    (h_tame : IsTameAtLevel τ p x) : IsTameAtLevel θ p (AdjoinRoot.of Q x) := by
  have h_semiconj : Function.Semiconj (AdjoinRoot.of Q) τ θ := fun a ↦ by simp [hθ, ← mk_C]
  have hθ_pow : θ ^ p = 1 := by
    refine RingHom.ext fun z ↦ ?_
    obtain ⟨q, rfl⟩ := mk_surjective z
    simp [iterate_mk_eq_mk_map_pow hθ, h_tame.pow_eq_one, RingHom.one_def]
  exact h_tame.of_semiconj (AdjoinRoot.of Q) h_semiconj hθ_pow

/-- Let `Q = charpoly Y`, let `w` invert `1 + m X` modulo `Q`, and let
`Yᴴ * (1 + m Y) ^ k = (-1) ^ k * Y` with `k ≤ 1`. Then `Q` divides `Q̄ ∘ (X * (-w) ^ k)`, where `Q̄`
applies `star` to the coefficients of `Q`: the value of `X * (-w) ^ k` at `Y` is `Yᴴ`, whose
characteristic polynomial is `Q̄`, and `charpoly Y` divides `(charpoly q(Y)).comp q` for every `q`.
-/
lemma dvd_map_comp_X_mul_neg_pow_of_charpoly_eq {Y : Matrix n n O} {m : O} {Q a w : O[X]}
    (hQ : Y.charpoly = Q) (hw₀ : a * Q + w * (1 + m • X) = 1) {k : ℕ} (hk : k ≤ 1)
    (hY_rel : Yᴴ * (1 + m • Y) ^ k = (-1) ^ k * Y) :
    Q ∣ (Q.map (starRingEnd O)).comp (X * (-w) ^ k) := by
  subst hQ
  have h_val : (X * (-w) ^ k).aeval Y = Yᴴ :=
    aeval_X_mul_neg_pow_eq_of_mul_one_add_smul_pow_eq hw₀ hk Y.aeval_self_charpoly hY_rel
  have h_conj : Yᵀ.map (starRingEnd O) = Yᴴ := rfl
  have h_char : Yᴴ.charpoly = Y.charpoly.map (starRingEnd O) := by
    rw [← h_conj, charpoly_map, charpoly_transpose]
  have h_dvd := charpoly_dvd_charpoly_aeval_comp (Y := Y) (X * (-w) ^ k)
  rwa [h_val, h_char] at h_dvd

/-- In `O[X]/Q`, let `θ` apply `τ` to the coefficients, and let `ρ` apply `star` to the
coefficients and send `X` to `X * (-w) ^ k`, where `w` inverts `1 + m X` and `τ m = m`. If `τ`
commutes with `star`, then `θ` and `ρ` commute. -/
lemma commute_of_forall_mk_eq {Q w : O[X]} {m : O} {k : ℕ} (hm : τ m = m)
    (hτ : ∀ x : O, τ (star x) = star (τ x)) {θ ρ : AdjoinRoot Q →+* AdjoinRoot Q}
    (hθ : ∀ q : O[X], θ (mk Q q) = mk Q (q.map τ))
    (hρ : ∀ q : O[X], ρ (mk Q q) = mk Q ((q.map (starRingEnd O)).comp (X * (-w) ^ k)))
    (hw : mk Q w * (1 + mk Q (C m) * mk Q X) = 1) : Commute θ ρ := by
  -- `θ` fixes `1 + m X`, hence also its inverse `w`.
  have hθ_unit : θ (1 + mk Q (C m) * mk Q X) = 1 + mk Q (C m) * mk Q X := by
    simp [hθ, hm, -mk_C, -mk_X]
  have hθw : mk Q (w.map τ) = mk Q w := by
    rw [← hθ]
    refine left_inv_eq_right_inv ?_ ((mul_comm _ _).trans hw)
    rw [← hθ_unit, ← map_mul, hw, map_one]
  refine (commute_iff_eq θ ρ).mpr ?_
  ext a
  · simp [hθ, hρ, hτ, ← mk_C, starRingEnd_apply]
  · simp [hθ, hρ, hθw, ← mk_X]

/-- Let `ρ` apply `star` to the coefficients of `O[X]/Q` and send `X` to `X * (-w) ^ k`, where
`k ≤ 1`, `w` inverts `1 + m X` and `star m = m`. Then `ρ` is an involution. -/
lemma sq_eq_one_of_forall_mk_eq {Q w : O[X]} {m : O} {k : ℕ} (hk : k ≤ 1)
    (hm_star : star m = m) {ρ : AdjoinRoot Q →+* AdjoinRoot Q}
    (hρ : ∀ q : O[X], ρ (mk Q q) = mk Q ((q.map (starRingEnd O)).comp (X * (-w) ^ k)))
    (hw : mk Q w * (1 + mk Q (C m) * mk Q X) = 1) : ρ ^ 2 = 1 := by
  -- `ρ` applies `star` twice to constants. On `X`, for `k = 1`: `ρ (1 + m X) = 1 - m X w = w`, so
  -- applying `ρ` to `w * (1 + m X) = 1` gives `ρ w * w = 1`, and `ρ (ρ X) = X * (-w) * (-ρ w) = X`.
  have hρ_X : ρ (mk Q X) = mk Q X * (-mk Q w) ^ k := by
    rw [hρ, Polynomial.map_X, X_comp, map_mul, map_pow, map_neg]
  have hρ_Cm : ρ (mk Q (C m)) = mk Q (C m) := by
    rw [hρ, Polynomial.map_C, C_comp, starRingEnd_apply, hm_star]
  interval_cases k
  · ext a
    · simp [hρ, ← mk_C, starRingEnd_apply]
    · simp [hρ_X, ← mk_X]
  · have hρw : ρ (mk Q w) * mk Q w = 1 := by
      have h_image : ρ (mk Q w) * (1 + mk Q (C m) * (mk Q X * (-mk Q w) ^ 1)) = 1 := by
        rw [← hρ_X, ← hρ_Cm, ← map_mul, ← map_one ρ, ← map_add, ← map_mul, hw]
      have h_w : 1 + mk Q (C m) * (mk Q X * (-mk Q w) ^ 1) = mk Q w := by
        linear_combination (-1 : AdjoinRoot Q) * hw
      rwa [h_w] at h_image
    have h_ρρX : ρ (ρ (mk Q X)) = mk Q X := by
      rw [hρ_X, map_mul, map_pow, map_neg, hρ_X]
      linear_combination mk Q X * hρw
    ext a
    · simp [hρ, ← mk_C, starRingEnd_apply]
    · simpa [sq, ← mk_X] using h_ρρX

/-- Descent in the `θ`-fixed part of the profinite ring `O[X]/Q`, for `τ` tame at level `0` fixing
`c` (with `c - star c` a unit), `m` fixed by `τ` and `star`, and `k ≤ 1`. Here `θ` applies `τ` to
the coefficients, and the involution `ρ`, commuting with `θ`, applies `star` to them and sends `X`
to `X * (-w) ^ k`, where `w` inverts `1 + m X`. Some `θ`-fixed unit `g`, the class of
`1 + m X ^ (1 - k) y` with `y` fixed by `θ`, has `g ^ (1 - k) * (1 + m X) * ρ g = g ^ k`. -/
lemma exists_fixed_isUnit_pow_mul_one_add_mul_eq_pow {m c : O}
    (h_tame_zero : IsTameAtLevel τ p 0) (hc : τ c = c) (hc_unit : IsUnit (c - star c))
    (hm_star : star m = m) (hm : τ m = m) {Q w : O[X]} (h_prof : IsProfiniteRing (AdjoinRoot Q))
    {k : ℕ} (hk : k ≤ 1) {θ ρ : AdjoinRoot Q →+* AdjoinRoot Q}
    (hθ : ∀ q : O[X], θ (mk Q q) = mk Q (q.map τ))
    (hρ : ∀ q : O[X], ρ (mk Q q) = mk Q ((q.map (starRingEnd O)).comp (X * (-w) ^ k)))
    (hw : mk Q w * (1 + mk Q (C m) * mk Q X) = 1) (h_comm : Commute θ ρ) (hρ_sq : ρ ^ 2 = 1) :
    ∃ (y : O[X]) (g : AdjoinRoot Q), mk Q (y.map τ) = mk Q y ∧
      g = mk Q (1 + m • (X ^ (1 - k) * y)) ∧ θ g = g ∧ IsUnit g ∧
      g ^ (1 - k) * (1 + mk Q (C m) * mk Q X) * ρ g = g ^ k := by
  -- The `θ`-fixed subring `F` is profinite, and `ρ` restricts to an involution `r` of `F`, tame at
  -- the level `m X ^ (1 - k)`. Descent along `r` solves the equation: by the norm theorem for
  -- `k = 0`, and by Hilbert 90 for `k = 1`.
  let F : Subring (AdjoinRoot Q) := θ.eqLocus 1
  have h_mem {q : O[X]} (hq : q.map τ = q) : mk Q q ∈ F := (hθ q).trans (congrArg _ hq)
  have hρ_mem (x : AdjoinRoot Q) (hx : x ∈ F) : ρ x ∈ F :=
    (RingHom.congr_fun h_comm.eq x).trans (congrArg ρ hx)
  let r : F →+* F := ρ.restrict F F hρ_mem
  have hr_val (x : F) : (r x : AdjoinRoot Q) = ρ x := rfl
  have hρ_of (a : O) : ρ (AdjoinRoot.of Q a) = AdjoinRoot.of Q (star a) := by
    rw [← mk_C, hρ, Polynomial.map_C, C_comp, starRingEnd_apply, mk_C]
  have hρ_root : ρ (root Q) = root Q * (-mk Q w) ^ k := by
    rw [← mk_X, hρ, Polynomial.map_X, X_comp, map_mul, map_pow, map_neg, mk_X]
  have hCm : (C m).map τ = C m := by rw [Polynomial.map_C, hm]
  -- `N j` is the class of `m X ^ (1 - j)`: `N 0 = m X` and `N 1 = m`
  let N (j : ℕ) : F := ⟨mk Q (C m), h_mem hCm⟩ * ⟨mk Q X, h_mem (map_X τ)⟩ ^ (1 - j)
  have hθ_tame : IsTameAtLevel θ p 0 := by
    simpa using isTameAtLevel_adjoinRoot_of_forall_mk_eq_mk_map hθ h_tame_zero
  have hF_prof : IsProfiniteRing F := h_prof.eqLocus hθ_tame
  have hr_tame : IsTameAtLevel r 2 (N k) := by
    let γ : F := ⟨mk Q (C c), h_mem (q := C c) (by rw [Polynomial.map_C, hc])⟩
    have hr_sq : r ^ 2 = 1 := RingHom.ext fun x ↦ Subtype.ext (RingHom.congr_fun hρ_sq x)
    -- `γ - r γ` is the class of the unit `c - star c`
    have hγ_unit : IsUnit (γ - r γ) :=
      .of_map F.subtype _ (by simp [γ, hr_val, hρ_of, hc_unit, IsUnit.map, ← map_sub])
    have hr_N : r (N k) = N k := by
      interval_cases k
      · simp [N, hr_val, hρ_of, hρ_root, hm_star, Subtype.ext_iff]
      · simp [N, hr_val, hρ_of, hm_star, Subtype.ext_iff]
    exact .of_sq_eq_one_of_isUnit_sub hr_sq hγ_unit hr_N
  have h_mul : mk Q w * ((1 + N 0 : F) : AdjoinRoot Q) = 1 := by simpa [N] using hw
  have hu : IsUnit (1 + N 0) := .of_map F.subtype _ (.of_mul_eq_one_right _ h_mul)
  -- For `k = 0` the unit `1 + m X` is fixed by `r`, hence a norm; for `k = 1` it has norm one,
  -- hence is a coboundary. Either way a unit `g ≡ 1` modulo `N k` splits it along `r`.
  obtain ⟨g, hg_dvd, hg⟩ : ∃ g : Fˣ, N k ∣ g - 1 ∧ g ^ (1 - k) * (1 + N 0) * r g = g ^ k := by
    interval_cases k
    · have hr_fix : r (1 + N 0) = 1 + N 0 := by
        simp [N, hr_val, hρ_of, hρ_root, hm_star, Subtype.ext_iff]
      obtain ⟨z, -, hz_lev, hz⟩ := hr_tame.exists_prod_range_pow_apply_eq (.inr hF_prof) hu hr_fix
        (by simp)
      -- `z⁻¹ * (z * r z) * r z⁻¹ = 1`
      have h_split : ((z⁻¹ : Fˣ) : F) * (1 + N 0) * r ((z⁻¹ : Fˣ) : F) = 1 := by
        simp [← hz, ← map_mul, prod_range_succ]
      exact ⟨z⁻¹, hz_lev, by simpa using h_split⟩
    · -- `r (1 + m X) = 1 - m X w`, and `(1 + m X) * (1 - m X w) = 1` because `w * (1 + m X) = 1`
      have h_norm_one : (1 + N 0) * r (1 + N 0) = 1 := by
        suffices h_val : (1 + mk Q (C m) * mk Q X) * (1 + -(mk Q (C m) * (mk Q X * mk Q w))) = 1 by
          simpa [N, hr_val, hρ_of, hρ_root, hm_star, Subtype.ext_iff] using h_val
        linear_combination -(mk Q (C m) * mk Q X) * hw
      have h_lev : N 1 ∣ (1 + N 0) - 1 := ⟨⟨mk Q X, h_mem (map_X τ)⟩, by simp [N]⟩
      have h_prod : ∏ i ∈ range 2, (r ^ i) (1 + N 0) = 1 := by
        simpa [prod_range_succ] using h_norm_one
      obtain ⟨g, hg_lev, hg⟩ := hr_tame.hilbert90_unit (.inr hF_prof) hu h_lev h_prod
      exact ⟨g, hg_lev, by simpa using hg⟩
  obtain ⟨y₀, hg_lev⟩ : ∃ y₀ : F, (g : F) - 1 = N k * y₀ := hg_dvd
  obtain ⟨y, hy⟩ : ∃ y : O[X], mk Q y = y₀ := mk_surjective (y₀ : AdjoinRoot Q)
  have hy_fix : mk Q (y.map τ) = mk Q y := by
    rw [← hθ, hy]
    exact y₀.prop
  have hg_mk : ((g : F) : AdjoinRoot Q) = mk Q (1 + m • (X ^ (1 - k) * y)) := by
    simpa [N, smul_eq_C_mul, mul_assoc, sub_eq_iff_eq_add', Subtype.ext_iff, hy] using hg_lev
  refine ⟨y, g, hy_fix, hg_mk, (g : F).prop, g.isUnit.map F.subtype, ?_⟩
  simpa [N, hr_val, Subtype.ext_iff] using hg

universe w in
/-- The polynomials `y`, `z`, `z'` over `O` solve the norm equations of
`New.exists_isTwistedRoot_of_charpoly_eq` at an element `B` of an `O`-algebra `A` with `star`. Write
`T` for the value of `1 + m X ^ (1 - k) y` at `B`. -/
structure IsTwistedRoot (τ : O →+* O) (p : ℕ) (m : O) (k : ℕ) {A : Type w} [Ring A] [StarRing A]
    [Algebra O A] (B : A) (y z z' : O[X]) : Prop where
  /-- `y` and `τ y` have the same value at `B`. -/
  aeval_map_eq : (y.map τ).aeval B = y.aeval B
  /-- If `τ` is tame at level `m`, then `1 + m z'` is a left inverse of `1 + m z` at `B`. -/
  aeval_mul_eq_one : IsTameAtLevel τ p m → aeval B ((1 + m • z') * (1 + m • z)) = 1
  /-- If `τ` is tame at level `m`, then `T` is the value of the twisted norm of `1 + m z`. -/
  aeval_twistedNorm_eq : IsTameAtLevel τ p m →
    aeval B (twistedNorm (Polynomial.map τ) p (1 + m • z)) = aeval B (1 + m • (X ^ (1 - k) * y))
  /-- If `B⋆ (1 + m B) ^ k = (-1) ^ k B`, then `T ^ (1 - k) (1 + m B) T⋆ = T ^ k`. -/
  pow_mul_star_eq_pow : star B * (1 + m • B) ^ k = (-1) ^ k * B →
    aeval B (1 + m • (X ^ (1 - k) * y)) ^ (1 - k) * (1 + m • B) *
      star (aeval B (1 + m • (X ^ (1 - k) * y))) = aeval B (1 + m • (X ^ (1 - k) * y)) ^ k

universe w in
/-- Roots in `O[X]/Q`. Let `O` be profinite, let `τ` be tame at level `0` (`τ ^ p = 1`, `0 < p`,
and some element has trace `1`), commute with `star` and fix `c`, with `c - star c` a unit. Let `m`
be fixed by `τ` and `star`, let `1 + m Y` be invertible, with `Y` hermitian (`k = 0`) or with
`Yᴴ (1 + m Y) = -Y` (`k = 1`), and let `Q = charpoly Y` be fixed by `τ`. Then some polynomials
`y`, `z`, `z'` satisfy `New.IsTwistedRoot τ p m k B y z z'` at every root `B` of `Q` in an
`O`-algebra `A` with a compatible `star`. -/
lemma exists_isTwistedRoot_of_charpoly_eq (hO : IsProfiniteRing O) {m c : O}
    (h_tame_zero : IsTameAtLevel τ p 0) (hc : τ c = c) (hc_unit : IsUnit (c - star c))
    (hτ : ∀ x : O, τ (star x) = star (τ x)) {Y : Matrix n n O} (hm_star : star m = m)
    (hm : τ m = m) {Q : O[X]} (hQ : Y.charpoly = Q) (hQτ : Q.map τ = Q) {k : ℕ} (hk : k ≤ 1)
    (hY_rel : Yᴴ * (1 + m • Y) ^ k = (-1) ^ k * Y) (hY_unit : IsUnit (1 + m • Y)) :
    ∃ y z z' : O[X], ∀ ⦃A : Type w⦄ [Ring A] [StarRing A] [Algebra O A] [StarModule O A] ⦃B : A⦄,
      Q.aeval B = 0 → IsTwistedRoot τ p m k B y z z' := by
  -- Work in `O[X]/Q` with two commuting maps: `θ`, acting by `τ` on coefficients, and an
  -- involution `ρ` that becomes `star` at each root `B` obeying the relation of `Y`. Solve for `T`
  -- in the `θ`-fixed ring by tame descent along `ρ`, write it as a norm by tame descent along `θ`,
  -- and evaluate at `B`.
  have h_coprime : IsCoprime Q (1 + m • X) := by
    rw [← hQ, ← isUnit_aeval_iff_isCoprime]
    simpa using hY_unit
  obtain ⟨a, w, hw₀⟩ : ∃ a w : O[X], a * Q + w * (1 + m • X) = 1 := h_coprime
  have hQ_monic : Q.Monic := hQ ▸ Y.charpoly_monic
  obtain ⟨θ, hθ⟩ :
      ∃ θ : AdjoinRoot Q →+* AdjoinRoot Q, ∀ q : O[X], θ (mk Q q) = mk Q (q.map τ) := by
    simpa using exists_adjoinRoot_map_comp (Q := Q) τ X (by rw [comp_X, hQτ])
  have hQ_dvd : Q ∣ (Q.map (starRingEnd O)).comp (X * (-w) ^ k) :=
    dvd_map_comp_X_mul_neg_pow_of_charpoly_eq hQ hw₀ hk hY_rel
  obtain ⟨ρ, hρ⟩ := exists_adjoinRoot_map_comp (starRingEnd O) (X * (-w) ^ k) hQ_dvd
  have hw : mk Q w * (1 + mk Q (C m) * mk Q X) = 1 := by
    simpa [smul_eq_C_mul] using congrArg (mk Q) hw₀
  have h_comm : Commute θ ρ := commute_of_forall_mk_eq hm hτ hθ hρ hw
  have hρ_sq : ρ ^ 2 = 1 := sq_eq_one_of_forall_mk_eq hk hm_star hρ hw
  have h_prof : IsProfiniteRing (AdjoinRoot Q) :=
    hO.of_addEquiv_pi (powerBasisAux' hQ_monic).equivFun.toAddEquiv
  obtain ⟨y, g, hy_fix, hg_mk, hθg, hg_unit, hg_rel⟩ :=
    exists_fixed_isUnit_pow_mul_one_add_mul_eq_pow h_tame_zero hc hc_unit hm_star hm h_prof hk hθ
      hρ hw h_comm hρ_sq
  -- At tame level `m` the `θ`-fixed unit `g ≡ 1 mod m` is a norm along `θ`.
  have hg_lev : AdjoinRoot.of Q m ∣ g - 1 := by simp [hg_mk, ← C_mul']
  have h_norm (ht : IsTameAtLevel τ p m) : ∃ (u : (AdjoinRoot Q)ˣ) (z' z : O[X]),
      (u : AdjoinRoot Q) = 1 + mk Q (m • z) ∧ (↑u⁻¹ : AdjoinRoot Q) = 1 + mk Q (m • z') ∧
      ∏ i ∈ range p, (θ ^ i) u = g := by
    obtain ⟨u, ⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩, hu⟩ :=
      (isTameAtLevel_adjoinRoot_of_forall_mk_eq_mk_map hθ ht).exists_prod_range_pow_apply_eq
        (.inr h_prof) hg_unit
        hθg hg_lev
    -- write the cofactors of `m` in `u - 1` and `u⁻¹ - 1` as classes of polynomials
    obtain ⟨z, rfl⟩ := mk_surjective a₁
    obtain ⟨z', rfl⟩ := mk_surjective b₁
    refine ⟨u, z', z, ?_, ?_, hu⟩
    · simpa [sub_eq_iff_eq_add', ← C_mul'] using ha₁
    · simpa [sub_eq_iff_eq_add', ← C_mul'] using hb₁
  choose! u z' z hz hz' hu_norm using h_norm
  refine ⟨y, z, z', fun A _ _ _ _ B hB ↦ ?_⟩
  -- Evaluate at the root `B` of `Q`, through the map `f` from `O[X]/Q` to `A`.
  let f : AdjoinRoot Q →ₐ[O] A :=
    Quotient.liftₐ _ (aeval B) (by simp [mem_span_singleton', hB])
  have hf (q : O[X]) : f (mk Q q) = q.aeval B := rfl
  refine ⟨?_, fun ht ↦ ?_, fun ht ↦ ?_, fun h_rel ↦ ?_⟩
  · rw [← hf, ← hf, hy_fix]
  · -- `1 + m z'` and `1 + m z` are the classes of `u⁻¹` and `u`
    simp [← hf, ← hz ht, ← hz' ht]
  · -- the twisted norm of `1 + m z` is the class of the `θ`-norm of `u`, which is `g`
    simp [← hf, ← (hu_norm ht).trans hg_mk, twistedNorm_map_eq_prod, hz ht,
      iterate_mk_eq_mk_map_pow hθ]
  · -- `f` turns `ρ` into `star`, since `X * (-w) ^ k` has the value `star B` at `B`.
    have h_star_root : (X * (-w) ^ k).aeval B = star B :=
      aeval_X_mul_neg_pow_eq_of_mul_one_add_smul_pow_eq hw₀ hk hB h_rel
    have hf_ρ (q : O[X]) : f (ρ (mk Q q)) = star (q.aeval B) := by
      rw [hρ, hf, aeval_comp, h_star_root, star_aeval]
    have hf_g : f g = aeval B (1 + m • (X ^ (1 - k) * y)) := by rw [hg_mk, hf]
    have hf_ρ_g : f (ρ g) = star (aeval B (1 + m • (X ^ (1 - k) * y))) := by rw [hg_mk, hf_ρ]
    have h_rel_f : f (g ^ (1 - k) * (1 + mk Q (C m) * mk Q X) * ρ g) = f (g ^ k) :=
      congrArg f hg_rel
    have hf_of (a : O) : f (AdjoinRoot.of Q a) = algebraMap O A a := by rw [← mk_C, hf, aeval_C]
    have hf_root : f (root Q) = B := by rw [← mk_X, hf, aeval_X]
    simpa [hf_g, hf_ρ_g, hf_of, hf_root, ← Algebra.smul_def] using h_rel_f

/-- Orthonormal frame. Let `O` be profinite, let `τ` be tame at level `0` (`τ ^ p = 1`, `0 < p`,
and some element has trace `1`), commute with `star` and fix `c`, with `c - star c` a unit. Then an
invertible hermitian matrix `h` fixed by `τ` has an orthonormal frame fixed by `τ`: a matrix `g`
with `gᴴ h g = 1` and `g.map τ = g`, of the form `g = 1 + W (h - 1)`. -/
lemma exists_fixed_orthonormal_frame (hO : IsProfiniteRing O) {c : O}
    (h_tame_zero : IsTameAtLevel τ p 0) (hc : τ c = c) (hc_unit : IsUnit (c - star c))
    (hτ : ∀ x : O, τ (star x) = star (τ x))
    {h : Matrix n n O} (hh_unit : IsUnit h) (h_herm : hᴴ = h) (h_fixed : h.map τ = h) :
    ∃ g W : Matrix n n O, g = 1 + W * (h - 1) ∧ g.map τ = g ∧ gᴴ * h * g = 1 := by
  -- Apply `exists_isTwistedRoot_of_charpoly_eq` with `m = 1`, `k = 0`, `Y = h - 1` at the root
  -- `B = h - 1`: it gives `T = 1 + (h - 1) * y(h - 1)` with `T * h * Tᴴ = 1`, and `g = Tᴴ`.
  have h_charpoly : (h - 1).charpoly.map τ = (h - 1).charpoly := by
    simp [← charpoly_map, h_fixed, Matrix.map_sub]
  have h_rel : (h - 1)ᴴ * (1 + (1 : O) • (h - 1)) ^ 0 = (-1) ^ 0 * (h - 1) := by simpa
  obtain ⟨y, _z, _z', hy⟩ := exists_isTwistedRoot_of_charpoly_eq hO h_tame_zero hc hc_unit hτ
    (star_one _) τ.map_one
    (Y := h - 1) rfl h_charpoly (k := 0) bot_le h_rel (by simpa)
  -- `y` is fixed by `τ` at `h - 1`, and `T * h * Tᴴ = 1`
  obtain ⟨hy_fix, -, -, h_polar⟩ := hy (h - 1).aeval_self_charpoly
  refine ⟨1 + (y.aeval (h - 1))ᴴ * (h - 1), (y.aeval (h - 1))ᴴ, rfl, ?_, ?_⟩
  · simp [conjTranspose_map _ hτ, map_aeval_matrix, h_fixed, hy_fix, Matrix.map_add, Matrix.map_sub]
  · -- `g` is `Tᴴ`, as `h - 1` is hermitian
    simpa [h_herm, star] using h_polar

end New

end UnitaryHilbert90

/-!
## Hilbert 90 for finite ideles

`New.hilbert90_finite_idele` is Hilbert's Theorem 90 for the finite adeles of `L` and an
automorphism `σ` of `L/K`, acting through `New.adeleMap`. It follows from Galois descent for the
semilinear map `x ↦ u * σ x`, together with the fact that two of its fixed points have a common
divisor that is again fixed.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Witt.WittTheorem
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.U.norm_det _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.BesselIndex end GRHReadable.New.BesselIndex
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Witt's theorem over fields and over Ô; quasi-reflections, Eichler maps, frames

`J` is a hermitian matrix over a commutative ring with involution, with form
`h(u, v) = star u ⬝ᵥ J *ᵥ v`, and `New.U J` is the group of invertible `g` with `gᴴ * J * g = J`.
For invertible such `J`, Witt's theorem says that left invertible matrices with equal Gram matrices
differ by an element of `New.U J`. It is proved over a field with nontrivial involution using
quasi-reflections. Let `E` be a CM field that contains a primitive root of unity of order 5040
(`New.HasPrimitiveRoot5040 E`). Over its integral finite adeles `New.Ô E`, invertible hermitian
matrices have orthonormal bases, units fixed by conjugation are norms, and Witt's theorem is proved
for the standard hermitian form and primitive matrices, with an integral unitary matrix. For the
split form `T.splitGram` with `ϱ` hyperbolic planes and middle block `T`, the file then studies the
frame `f = (e₁, …, e_ϱ, z)` (`𝔰.besselFrame`, whose last entry `𝔰.besselFrame 𝔰.top` is `z`) and the
action of the unipotent group `New.Shape.Form.besselU` on it.

## Main definitions and results

* `New.quasiReflection`: the quasi-reflection along `v`, for a unit `σ` with `σ + star σ = h(v, v)`.
* `New.witt_of_quasiReflection_mem`: left invertible `X`, `Y` with the same Gram matrix satisfy
  `g * X = Y` for some `g` in any subgroup of `New.U J` that contains all quasi-reflections.
* `New.witt`: the same with `g` in `New.U J`.
* `New.exists_orthonormal_Ô`: a hermitian matrix invertible over `Ô` is `Ô`-congruent to `1`.
* `New.witt_Ô`: Witt's theorem for primitive `n × k` matrices over `Ô`.
* `New.exists_unitary_eq_eichlerMap`: for hermitian `J`, the Eichler map
  `v ↦ v + h(u, v) x - h(x, v) (u + ς x)` (`New.eichlerMap`) is an isometry if `x` is isotropic, `u`
  is orthogonal to `x` and `ς + star ς = h(u, u)`.

Notions from other files:
* `New.Shape`: the data `𝔰` of a number `ϱ` of hyperbolic planes and a finite index set `κ`. A
  `T : 𝔰.Form A` is a square matrix indexed by `κ` and one more index `z`.
* `New.Shape.Form.splitGram`: the Gram matrix of ϱ hyperbolic planes and a middle space with Gram
  matrix T: identity blocks pair the first and last ϱ indices, T is the middle block, all else is
  zero. Its unitary group is `T.G`.
* `New.Shape.Form.frameGram`: the (ϱ+1) × (ϱ+1) matrix of the products h(f_j, γ f_l) of the frame f
  with its image under γ, where h is the form `New.Shape.Form.splitGram T`.
* `New.frameMatrix`: the submatrix of γ on the rows and columns of the frame.
* `New.intGL`: for a subring O of R, the subgroup GL_n(O) of GL_n(R): matrices with entries in O
  whose inverse has entries in O.

## Relation to the literature

Known; see `Lib.Adelic.Witt.IwasawaDecomposition`, `Lib.DiscreteSeries.Bruhat.FloorGroups` and
`Lib.DiscreteSeries.Bruhat.ComplexPlace` for sources.
-/

/-!
## Left invertible and primitive matrices, quasi-reflections

* `New.IsPrimitiveMatrix`: a matrix and some left inverse of it have entries in a subring.
-/

/-!
## Orthonormal bases and norms over Ô

Two consequences of `E` containing a primitive root of unity of order `7! = 5040`
(`New.HasPrimitiveRoot5040`), for the ring `New.Ô` of integral finite adeles of a CM field `E`. This
hypothesis is stronger than `E/E⁺` being unramified at the finite places. It is used through an
element `z` of `Ô E` with `z - star z` a unit (`New.exists_isUnit_sub_star_Ô`), which gives
orthonormal frames over the profinite ring `Ô E` (`New.exists_fixed_orthonormal_frame`).

* `New.exists_orthonormal_Ô`: a hermitian matrix invertible over `Ô` is `Ô`-congruent to `1`.
* `New.exists_unit_star_mul_self_eq`: a conjugation-invariant unit of `Ô` is a norm `star x * x`;
  this is the case of `1 × 1` matrices.
-/

section OrthonormalFrame

open _root_.GRHReadable.Matrix _root_.Matrix _root_.NumberField

namespace New

variable {E n : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype n] [DecidableEq n]

/-- If the CM field `E` contains a primitive root of unity of order 5040, the ring `Ô E` of its
integral finite adeles has an element `z` such that `z - star z` is a unit. -/
lemma exists_isUnit_sub_star_Ô [HasPrimitiveRoot5040 E] : ∃ z : Ô E, IsUnit (z - star z) := by
  obtain ⟨z, hz⟩ : ∃ z : 𝓞 E, IsUnit (z - star z) := HasPrimitiveRoot5040.exists_isUnit_sub_star
  have h_star : star (algebraMap (𝓞 E) (Ô E) z) = algebraMap (𝓞 E) (Ô E) (star z) := by
    ext v : 3
    simp
  exact ⟨algebraMap (𝓞 E) (Ô E) z,
    by simpa only [h_star, map_sub] using hz.map (algebraMap (𝓞 E) (Ô E))⟩

/-- Let the CM field `E` contain a primitive root of unity of order 5040. An invertible hermitian
matrix `b` over the ring `Ô E` of integral finite adeles has an orthonormal frame `g` that is
congruent to `1` modulo the left ideal generated by `b - 1`. -/
lemma exists_orthonormal_frame_Ô [HasPrimitiveRoot5040 E] {b : Matrix n n (Ô E)}
    (hb_unit : IsUnit b) (hb_herm : bᴴ = b) :
    ∃ g W : Matrix n n (Ô E), g = 1 + W * (b - 1) ∧ gᴴ * b * g = 1 := by
  -- This is `exists_fixed_orthonormal_frame` for the trivial automorphism.
  obtain ⟨z, hz⟩ := exists_isUnit_sub_star_Ô (E := E)
  obtain ⟨g, W, hg, -, h_frame⟩ := exists_fixed_orthonormal_frame isProfiniteRing_intAdeles
    isTameAtLevel_one rfl hz (by simp) hb_unit hb_herm rfl
  exact ⟨g, W, hg, h_frame⟩

end New

end OrthonormalFrame

section OrthonormalAdelic

open _root_.GRHReadable.Matrix _root_.Matrix _root_.NumberField _root_.GRHReadable.New

variable {E : Type _} {n : Type _} [Field E] [NumberField E] [Fintype n]
variable [IsCMField E] [HasPrimitiveRoot5040 E]

/-- Let the CM field `E` contain a primitive root of unity of order 5040. Every
conjugation-invariant finite adele `u` of `E` that is a local unit at every finite place is the norm
`star x * x` of a unit `x` of the ring `Ô E` of integral finite adeles.

Units are norms in unramified extensions of local fields (cf. Jacobowitz, Kirschmer). This is the
quadratic case of conjugation on `E`, at all finite places at once, split places included. -/
lemma New.exists_unit_star_mul_self_eq {u : 𝔸f E} (hu_star : star u = u)
    (hu_val : ∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 E), Valued.v (u w) = 1) :
    ∃ x : (Ô E)ˣ, star (x : 𝔸f E) * x = u := by
  -- The case of `1 × 1` matrices of `exists_orthonormal_frame_Ô`: some `c` has
  -- `star c * u * c = 1`, and then `u` is the norm of `c⁻¹ = star c * u`.
  let u' : Ô E := ⟨u, mem_Ô.2 fun w ↦ (hu_val w).le⟩
  have hu'_star : star u' = u' := Subtype.ext (by simpa using hu_star)
  obtain ⟨g, -, -, hg⟩ := exists_orthonormal_frame_Ô
    ((isUnit_Ô.2 hu_val : IsUnit u').map (scalar Unit)) (by simp [hu'_star])
  let c : Ô E := g () ()
  have hc : star c * u' * c = 1 := by simpa [Matrix.mul_apply] using congrFun₂ hg () ()
  have h_norm : star (star c * u') * (star c * u') = u' := by
    rw [star_mul', star_star, hu'_star]
    linear_combination u' * hc
  exact ⟨.mkOfMulEqOne (star c * u') c hc, by simpa using congrArg Subtype.val h_norm⟩

end OrthonormalAdelic

/-!
## Witt's theorem over Ô

Witt's theorem for the standard hermitian form over the integral finite adeles `New.Ô E` of a CM
field `E`: primitive matrices with the same Gram matrix differ by an integral unitary matrix.

* `New.isPrimitiveMatrix_iff`: a square matrix is primitive over `O` iff it lies in `New.intGL n O`.

The proof finds an invertible `a` with `a * X = Y` and `aᴴ * Y = X`. It then makes `a` unitary with
an orthonormal frame of `aᴴ * a` (`New.exists_orthonormal_frame_Ô`).
-/

/-!
## The unipotent Bessel group acting on the frame

The basis indices `New.Shape.BesselIndex` are `e₁, …, e_ϱ`, then the middle indices (those of `κ`
and `z`), then `e*₁, …, e*_ϱ`.

* `New.eq_one_of_mem_besselU_of_fix`: an element of `New.Shape.Form.besselU` that fixes ϱ vectors
  whose coordinates at `e*₁, …, e*_ϱ` form the identity matrix is trivial.
-/

namespace New

section FrameAction

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Fin _root_.Matrix.Fin _root_.Sum _root_.Function _root_.GRHReadable.New.BesselIndex

variable {A : Type*} [CommRing A] {𝔰 : Shape}
variable {T : 𝔰.Form A} [StarRing A]
variable {x x' γ : T.G}

@[simp]
lemma besselFrame_castSucc (a : Fin 𝔰.ϱ) : 𝔰.besselFrame (castSucc a) = inl a := by
  simp [besselFrame]

@[simp]
lemma besselFrame_top : 𝔰.besselFrame 𝔰.top = 𝔰.z := by simp [besselFrame]

/-- The vector in position `a` of the frame (e₁, …, e_ϱ, z) has level `a`, where `level` is the
grading of the basis indices for which `New.Shape.Form.besselU` is block unitriangular. -/
lemma level_besselFrame (a : Fin (𝔰.ϱ + 1)) : level (𝔰.besselFrame a) = a := by
  induction a using lastCases <;> simp [level]

end FrameAction

end New

/-!
## Eichler isometries and leading minors of the frame matrix

Eichler maps in the unitary group `New.U J`, and the matrix `Z(γ) = T.frameGram γ` of the products
of the frame with its image under `γ`.

* `New.Filling.frameGram_inv`: `Z(γ⁻¹) = Z(γ)ᴴ` when the split form is hermitian and invertible.
-/

section EichlerMaps

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Fintype _root_.Fin _root_.Matrix.Fin

namespace New

variable {A : Type*} [CommRing A] [StarRing A]
variable {n : Type*} [Fintype n] [DecidableEq n]

variable {𝔰 : Shape} {T : 𝔰.Form A} {γ : T.G}

/-- If the split form `T.splitGram` is hermitian and invertible, then `Z(γ⁻¹) = Z(γ)ᴴ` for unitary
`γ`, where `Z(γ) = T.frameGram γ` is the matrix of the products `h(f_j, γ f_l)`. -/
@[simp]
lemma Filling.frameGram_inv [h : Floors.IsHermitianUnit T.splitGram] :
    T.frameGram ↑γ⁻¹ = (T.frameGram γ)ᴴ := by
  -- `J γ⁻¹ = γᴴ J` for unitary `γ`, and `J` is hermitian.
  simp [h.conjTranspose_eq, ← U.form_mul_inv_eq, frameGram]

end New

end EichlerMaps
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Unitary.ComponentsAndBlockSums
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.U.norm_det _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MonoidHom end GRHReadable.MonoidHom
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
namespace GRHReadable.New.Weil end GRHReadable.New.Weil
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Components of unitary adelic points at places; sums and moves of hermitian spaces

Elements of the finite adelic unitary group `New.Gf` of a CM field are studied through their
components `g.atPlace w`. The component at `w̄` is determined by the one at `w`, and is `1` exactly
when that one is, so supports have the form `S ∪ S̄`. Elements are cut along the idempotent
`New.idem` of a set of places. A hermitian space with a point `New.Space E n s` is a matrix `J` over
`E` together with `x` in `GL n (𝔸 E)` such that `xᴴ J x` is the diagonal matrix of the signs `s` at
infinity and `1` at the finite places.

## Main definitions and results

* `New.Gf.componentOn`: keeps the components at `S ∪ S̄` and replaces the others by `1`.
* `New.Gf.exists_supportedOn_mul_trivialOn`: splitting into a part supported on `S ∪ S̄` and one
  trivial there.
* `New.Gf.mem_of_stdLevel_le_of_supportedOn_le`: `New.stdLevel` and the elements supported at one
  pair `w, w̄` generate the group.
* `New.range_ofSplitPlace`, `New.ofSplitPlaces`: elements with prescribed components at split
  places.
* `New.U.sum`, `New.G.sum`, `New.Space.sum`: block diagonal sums.
* `New.G.neg`, `New.Space.neg`: passing from signs `s` to `-s` (and from `J` to `-J`).
* `New.signedSpace`: the standard space with matrix `diag(s)`.

Notions from other files:
* `New.idem`: The finite adele with component 1 at the places of a set and 0 elsewhere.
* `New.ofSplitPlace`: For a split place w, the homomorphism GL_n(E_w) → G_f sending g to the unitary
  element with component g at w and 1 off w, w̄.
* `New.G`: The adelic unitary group G = G_∞ × G_f (an element `g` has adelic matrix `g.adeleMatrix`)
  for signs s at the infinite places and the identity matrix at the finite places.
* `New.stdForm`: The diagonal adelic matrix that is diag(s) at infinity and 1 at the finite places.
-/

noncomputable section

/-!
## Components at sets of places and elements at split places

Conventions: `star` is complex conjugation, on places too; `New.Gf.supportedOn` is the subgroup
trivial outside `S ∪ S̄` and `New.Gf.trivialOn` the one trivial on `S`; `New.localIntGL` is
`GL_n(O_w)`, and `New.stdLevel` is the subgroup of `New.Gf` of integral matrices with integral
inverse.
-/

namespace New

open _root_.GRHReadable.New.Gf _root_.NumberField _root_.Filter _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MonoidHom _root_.MonoidHom

section ComponentsAtPlaces

variable {E : Type*} [Field E] [NumberField E] {n : Type*} [Fintype n] [DecidableEq n]

/-- For a set `S` of places, cutting `g` along the idempotent of `S` (`cutGL`) keeps the component
`g.map (evalAt w)` at `w` if `w ∈ S` and replaces it by `1` otherwise. -/
lemma map_evalAt_cutGL (w : FinPlace E) (S : Set (FinPlace E)) [Decidable (w ∈ S)]
    (g : GL n (𝔸f E)) :
    (cutGL (idem_mul_self S) g).map (evalAt w) = if w ∈ S then g.map (evalAt w) else 1 := by
  aesop (add simp [cutGL, Matrix.one_apply])

/-- A matrix over the finite adeles lies in `intGL n (Ô E) = GL_n(Ô)` (entries of `g` and `g⁻¹` in
`Ô`), where `Ô` is the ring of integral finite adeles, if and only if its component at each place
`w` lies in `localIntGL n w = GL_n(O_w)`. -/
lemma mem_intGL_Ô {g : GL n (𝔸f E)} :
    g ∈ intGL n (Ô E) ↔ ∀ w : FinPlace E, g.map (evalAt w) ∈ localIntGL n w := by
  simp [Ô, ← map_inv, mem_intGL, forall_and, forall_comm (α := FinPlace E)]

variable [IsCMField E] (S : Set (FinPlace E)) {g k : Gf E n} {u : FinPlace E} (w : FinPlace E)

/-- The set S ∪ S̄ of the finite places in S and their complex conjugates. -/
abbrev _root_.GRHReadable.Set.conjClosure : Set (FinPlace E) := S ∪ star ⁻¹' S

@[fun_prop]
lemma Gf.continuous_atPlace : Continuous (Gf.atPlace (n := n) w) := by
  simp only [atPlace, MonoidHom.coe_comp]
  fun_prop

variable {S w}

@[ext]
lemma Gf.ext (h_eq : ∀ w : FinPlace E, g.atPlace w = k.atPlace w) : g = k :=
  Subtype.ext (GL_ext_evalAt h_eq)

/-! ### Integrality and supports in the unitary group -/

/-- For a unitary adelic matrix `g` and places with `ū = w`, the component at `w` is the
transpose of the conjugate (`conjLoc`, carrying `E_u` to `E_w`) of the inverse of the component
at `u`. -/
lemma Gf.atPlace_star (huw : star u = w) :
    g.atPlace w = ((g.atPlace u)⁻¹.val.map (conjLoc huw))ᵀ := by
  -- `g` is unitary, so `g = star g⁻¹`; take components at `w`
  change g.val.val.map (evalAt w) = _
  rw [show g.val.val = (g⁻¹).val.valᴴ from U.inv_val_eq_conjTranspose g⁻¹]
  exact evalAt_star_GL huw (g⁻¹).val

/-- An element lies in the integral subgroup `stdLevel` if and only if each of its components lies
in `localIntGL n w = GL_n(O_w)`. -/
lemma mem_stdLevel_iff : g ∈ stdLevel E n ↔ ∀ w : FinPlace E, g.atPlace w ∈ localIntGL n w :=
  mem_intGL_Ô

/-- By unitarity, the component at `w̄` is integral if and only if the component at `w` is. -/
@[simp]
lemma Gf.atPlace_star_mem_iff :
    g.atPlace (star w) ∈ localIntGL n (star w) ↔ g.atPlace w ∈ localIntGL n w := by
  simp_all [iff_def, ← map_inv, atPlace_star, mem_LocInt, mem_intGL]

/-- `g` is supported on `S ∪ S̄` if and only if its component is `1` at every place `w` with
neither `w` nor `w̄` in `S`. -/
@[simp low]
lemma Gf.mem_supportedOn :
    g ∈ supportedOn n S ↔ ∀ w : FinPlace E, w ∉ S → star w ∉ S → g.atPlace w = 1 := by
  simp [supportedOn]

@[simp low]
lemma Gf.mem_trivialOn : g ∈ trivialOn n S ↔ ∀ w ∈ S, g.atPlace w = 1 := by simp [trivialOn]

/-- By unitarity, the component at `w̄` is `1` if and only if the component at `w` is. -/
lemma Gf.atPlace_star_eq_one_iff : g.atPlace (star w) = 1 ↔ g.atPlace w = 1 := by
  have h_imp (u v : FinPlace E) (huv : star u = v) (hu : g.atPlace u = 1) : g.atPlace v = 1 :=
    Units.ext (by simp [atPlace_star huv, hu])
  exact ⟨h_imp (star w) w (star_star w), h_imp w (star w) rfl⟩

/-- If `g` is supported on `S ∪ S̄` and `k` is trivial on `S`, one of them is `1` at each place. -/
lemma Gf.atPlace_eq_one_or (hg : g ∈ supportedOn n S) (hk : k ∈ trivialOn n S) :
    ∀ u : FinPlace E, g.atPlace u = 1 ∨ k.atPlace u = 1 := by
  grind [mem_supportedOn, mem_trivialOn, atPlace_star_eq_one_iff]

/-- An element supported on `S ∪ S̄` commutes with one that is trivial on `S`. -/
lemma Gf.commute_supportedOn_trivialOn (hg : g ∈ supportedOn n S) (hk : k ∈ trivialOn n S) :
    Commute g k :=
  ext fun u ↦ by rcases atPlace_eq_one_or hg hk u with h_one | h_one <;> simp [h_one]

/-- An element supported on `S ∪ S̄` is integral if and only if its components at the places
of `S` are integral. -/
lemma Gf.mem_stdLevel_iff_of_supportedOn (hg : g ∈ supportedOn n S) :
    g ∈ stdLevel E n ↔ ∀ w ∈ S, g.atPlace w ∈ localIntGL n w := by
  grind [atPlace_star_mem_iff, mem_stdLevel_iff, mem_supportedOn, one_mem]

/-! ### The part supported on `S ∪ S̄`, and generation by local elements -/

@[simp]
lemma star_idem_conjClosure : star (idem S.conjClosure) = idem S.conjClosure := by
  simp [star_idem, S.union_comm]

variable (n S) in
/-- The endomorphism of the finite adelic unitary group that keeps the components at the places
of S ∪ S̄ and replaces the others by 1. -/
def Gf.componentOn : Gf E n →* Gf E n := U.cutAt (idem_mul_self S.conjClosure) star_idem_conjClosure

open scoped _root_.Classical in
@[simp]
lemma Gf.atPlace_componentOn :
    (componentOn n S g).atPlace w = if w ∈ S.conjClosure then g.atPlace w else 1 :=
  map_evalAt_cutGL w S.conjClosure g.val

end ComponentsAtPlaces

section SplitPlaces

variable {E : Type*} [Field E] [NumberField E] {n : Type*} [Fintype n] [DecidableEq n]
  [IsCMField E] {w : FinPlace E} (hw : star w ≠ w) (g : GL n (LocField w))

/-! ### Split places -/

/-- For a place `w ≠ w̄`, the component of `ofSplitPlace hw g` (the unitary element with component
`g` at `w`) at a place other than `w` and `w̄` is `1`. -/
@[local simp]
lemma atPlace_ofSplitPlace_of_ne {u : FinPlace E} (hu : u ≠ w) (hu_star : star u ≠ w) :
    (ofSplitPlace hw g).atPlace u = 1 := by
  simp_all [ofSplitPlace, atPlace, evalAt_star_singleGL]

@[simp]
lemma ofSplitPlace_mem_supportedOn :
    ofSplitPlace hw g ∈ supportedOn n ({w} : Set (FinPlace E)) := by aesop

/-- For a split place `w`, the element `ofSplitPlace hw g` is integral if and only if
`g ∈ localIntGL n w = GL_n(O_w)`. -/
@[simp]
lemma ofSplitPlace_mem_stdLevel : ofSplitPlace hw g ∈ stdLevel E n ↔ g ∈ localIntGL n w := by
  simp [mem_stdLevel_iff_of_supportedOn (ofSplitPlace_mem_supportedOn hw g)]

/-- For a split place `w`, the embedding `ofSplitPlace hw` of `GL_n(E_w)` into the finite adelic
unitary group is continuous. -/
@[fun_prop]
lemma continuous_ofSplitPlace : Continuous (ofSplitPlace (n := n) hw) := by
  -- the matrix of `singleGL w g` is `1` plus the matrix `g - 1` embedded entrywise at `w`
  have h_locGL : Continuous (singleGL w : GL n (LocField w) → GL n (𝔸f E)) :=
    Continuous.units_map _
      (by fun_prop : Continuous fun g : Matrix n n (LocField w) ↦ 1 + (g - 1).map (singleAdele w))
  -- `ofSplitPlace hw g` is `singleGL w g * star (singleGL w g⁻¹)`
  exact Continuous.subtype_mk
    (f := fun g : GL n (LocField w) ↦ singleGL w g * star (singleGL w g⁻¹)) (by fun_prop) _

variable {S : Finset (FinPlace E)} (hS : ∀ w ∈ S, star w ∉ S)

/-- For a finite set `S` of finite places disjoint from `S̄`, the homomorphism sending a family
`(g_w)` in `∏ w ∈ S, GL_n(E_w)` to the unitary element with component `g_w` at each `w` in `S`
and `1` off `S ∪ S̄`. -/
def ofSplitPlaces : (∀ w : S, GL n (LocField w.val)) →* Gf E n :=
  -- the factors commute: at each place one of the two is trivial
  noncommPiCoprod (fun w : S ↦ ofSplitPlace (n := n) (w := w.val) (by grind)) fun v w hvw g h ↦
    commute_supportedOn_trivialOn (ofSplitPlace_mem_supportedOn _ _) (by simp (disch := grind))

/-- For a finite set `S` of places of the CM field `E` disjoint from `S̄` and a family
`g w ∈ GL_n(E_w)` for `w` in `S`, the component at `w ∈ S` of the finite adelic unitary element
`ofSplitPlaces hS g` (the product of the elements `ofSplitPlace _ (g w)` concentrated at `w, w̄`) is
`g w`. -/
@[simp]
lemma atPlace_ofSplitPlaces (g : (i : S) → GL n (LocField (i : FinPlace E))) (w : S) :
    (ofSplitPlaces (n := n) hS g).atPlace w = g w := by
  classical
  -- Take the factor at `w` out of the product; the other factors are trivial at `w`.
  have h_split : ∀ v : S, star (v : FinPlace E) ≠ v := by grind
  have h_other : ∀ v ∈ (Finset.univ : Finset S).erase w,
      (ofSplitPlace (n := n) (h_split v) (g v)).atPlace w = 1 :=
    fun v hv ↦ atPlace_ofSplitPlace_of_ne (h_split v) (g v) (by grind) (by grind)
  -- `erw`: the commutation proof in `ofSplitPlaces` has a type equal to `Pairwise …` only up to
  -- unfolding `Pairwise`, so `rw` does not find the pattern
  erw [noncommPiCoprod_apply, ← Finset.mul_noncommProd_erase (a := w) (h := Finset.mem_univ w)]
  simp only [map_mul, atPlace_ofSplitPlace, mul_eq_left]
  exact (Gf.atPlace (w : FinPlace E)).ker.noncommProd_mem _ h_other

end SplitPlaces

end New

/-!
## Constructions on hermitian spaces with a point

Negation of spaces and the standard spaces need an element of norm `-1` in the integral finite
adeles (`New.Weil.normNegOne`), which exists under the hypothesis `New.HasPrimitiveRoot5040`: the
field contains a primitive root of unity of order `5040`.
-/

section SpaceOperations

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix

namespace New

section

variable {m n R : Type*} [DecidableEq m] [DecidableEq n] [CommRing R]

/-! ### Sign matrices, and blocks and reindexing over a ring -/

/-- The homomorphism GL_m(R) × GL_n(R) → GL_{m+n}(R) sending (g, h) to the block diagonal matrix
diag(g, h). -/
@[simps! apply_val]
def blockGL [Fintype m] [Fintype n] : GL m R × GL n R →* GL (m ⊕ n) R where
  toFun g :=
    { val := fromBlocks g.1 0 0 g.2
      inv := fromBlocks ↑g.1⁻¹ 0 0 ↑g.2⁻¹
      val_inv := by simp [fromBlocks_multiply]
      inv_val := by simp [fromBlocks_multiply] }
  map_one' := by ext : 1; simp
  map_mul' g h := by ext : 1; simp [fromBlocks_multiply]

/-- The block diagonal sum of the sign matrices `signMatrix s = diag(s)` and `signMatrix t` of s and
t is that of the concatenated signs. -/
lemma signMatrix_sum (s : m → ℤˣ) (t : n → ℤˣ) :
    fromBlocks (signMatrix s) 0 0 (signMatrix t) = signMatrix (n := m ⊕ n) (s ⊕ᵥ t) := by
  simp [signMatrix]

@[simp]
lemma signMatrix_neg (s : n → ℤˣ) : signMatrix (-s) = -signMatrix (n := n) s := by simp [signMatrix]

variable [Fintype m] [Fintype n] [StarRing R] (e : m ≃ n) {J : Matrix m m R}

/-- For a bijection e of index sets, the isomorphism GL_m(R) ≅ GL_n(R) relabelling rows and
columns along e. -/
@[simps! apply_val]
def reindexGL : GL m R ≃* GL n R := Units.mapEquiv (reindexRingEquiv R e).toMulEquiv

/-- The block embedding `U J × U J' → U J''`, `(g, h) ↦ diag(g, h)`, where `J''` is the block
diagonal sum of `J` and `J'`. -/
def U.sum {J' : Matrix n n R} {J'' : Matrix (m ⊕ n) (m ⊕ n) R} (h : fromBlocks J 0 0 J' = J'') :
    U J × U J' →* U J'' :=
  (blockGL.comp ((U J).subtype.prodMap (U J').subtype)).codRestrict (U J'') <| by
    aesop (add simp [mem_U, fromBlocks_conjTranspose, fromBlocks_multiply])

/-- The block diagonal homomorphism U_m(R) × U_n(R) → U_{m+n}(R), (g, h) ↦ diag(g, h), between
the unitary groups of identity matrices. -/
abbrev U.blockSumOne :
    U (1 : Matrix m m R) × U (1 : Matrix n n R) →* U (1 : Matrix (m ⊕ n) (m ⊕ n) R) :=
  sum (fromBlocks_one (l := m) (m := n) (α := R))

/-- Renaming the basis by `e` identifies the unitary group of `J` with that of the form `J'`
obtained from `J` by the same renaming of rows and columns. -/
def U.reindex {J' : Matrix n n R} (h : J.submatrix e.symm e.symm = J') : U J ≃* U J' where
  toEquiv := (reindexGL e).subtypeEquiv <| by
    subst h
    simp [← ext_iff, reindex_equiv e.symm, mem_U]
  map_mul' := by simp

variable {l : Type*} [Fintype l] [DecidableEq l] (e : m ⊕ l ≃ n)

/-- The block diagonal embedding U(1_m) × U(1_l) → U(1_n) of unitary groups of identity
matrices, along a bijection of the disjoint union of m and l with n. -/
def U.block : U (1 : Matrix m m R) × U (1 : Matrix l l R) →* U (1 : Matrix n n R) :=
  (reindex e (submatrix_one_equiv e.symm)).toMonoidHom.comp blockSumOne

/-- The matrix of the image of a pair `g = (g₁, g₂)` of unitary matrices (`New.U J` is the unitary
group of the form `J`) under `New.U.block e` is diag(g₁, g₂) with rows and columns relabelled
along `e`. -/
@[simp]
lemma U.block_val (g : U (1 : Matrix m m R) × U (1 : Matrix l l R)) :
    (block e g).val.val = (fromBlocks g.1 0 0 g.2).submatrix e.symm e.symm := rfl

end

section

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] {s : n → ℤˣ} {t : m → ℤˣ}

/-! ### The adelic unitary groups -/

/-- The block diagonal embedding of the product of the adelic unitary groups for signs s and t
into the one for the concatenated signs. -/
def G.sum : G E s × G E t →* G E (s ⊕ᵥ t) :=
  .prod (.mk' (fun g w ↦ U.sum (signMatrix_sum s t) (g.1.1 w, g.2.1 w))
      (by simp [← map_mul, funext_iff]))
    ((U.sum (by simp)).comp (.prodMap (.snd (GInf E s) (Gf E n)) (.snd (GInf E t) (Gf E m))))

/-- The adelic matrix (`New.G.adeleMatrix`) of the block sum of g₁ and g₂ is diag(g₁, g₂). -/
@[simp]
lemma G.adeleMatrix_sum (g : G E s × G E t) :
    (sum g).adeleMatrix = g.1.adeleMatrix.fromBlocks 0 0 g.2.adeleMatrix := by
  ext (i | i) (j | j) <;> rfl

/-- The isomorphism between the adelic unitary groups for signs s and −s that is the identity on
matrices, since U(J) = U(−J) at each infinite place. -/
def G.neg : G E s ≃* G E (-s) :=
  .prodCongr (.piCongrRight fun _ ↦ MulEquiv.subgroupCongr (by simp [U])) (.refl (Gf E n))

end

variable {E : Type*} [Field E] [CMType E] {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
  [DecidableEq n] {s : n → ℤˣ} {t : m → ℤˣ} (V : Space E n s) (e : n ≃ m) (h : s ∘ e.symm = t)
  (g : G E s)

section

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] (e : n ≃ m) (h : s ∘ e.symm = t)
  (g : G E s)

@[simp]
lemma G.adeleMatrix_neg : (neg g).adeleMatrix = g.adeleMatrix := by ext <;> rfl

/-- For a bijection of index sets carrying signs s to signs t, the isomorphism of the
corresponding adelic unitary groups relabelling rows and columns in every component. -/
def G.reindex : G E s ≃* G E t :=
  toUnitary.trans ((U.reindex e (by simp [← h, stdForm])).trans toUnitary.symm)

@[simp]
lemma G.adeleMatrix_reindex :
    (reindex e h g).adeleMatrix = g.adeleMatrix.submatrix e.symm e.symm := rfl

end

variable [HasPrimitiveRoot5040 E]

/-! ### A unit of norm `-1` and the standard spaces -/

/-- For a field `E` with a primitive root of unity of order 5040, a chosen element ε of Ô with
ε̄ε = −1, as a unit with inverse −ε̄. It exists by `New.exists_unit_star_mul_self_eq`. -/
def Weil.normNegOne {E : Type*} [Field E] [NumberField E] [IsCMField E] [HasPrimitiveRoot5040 E] :
    (Ô E)ˣ :=
  have h_norm := exists_unit_star_mul_self_eq (u := -1) (by simp) (by simp)
  Units.mkOfMulEqOne h_norm.choose (-star h_norm.choose.1) (by
    ext1
    rw [mul_neg]
    change -(h_norm.choose.val.val * star h_norm.choose.val.val) = (1 : 𝔸f E)
    grind)

open _root_.GRHReadable.New.Weil

@[simp]
lemma star_normNegOne_mul_self {E : Type*} [Field E] [NumberField E] [IsCMField E]
    [HasPrimitiveRoot5040 E] : star normNegOne.val.val * normNegOne.val.val = (-1 : 𝔸f E) := by
  simpa [normNegOne] using (exists_unit_star_mul_self_eq (E := E) (u := -1) (by simp)
    (by simp)).choose_spec

variable (E)

/-- The idele that is 1 at the infinite places and whose finite part is the unit
ε = `New.Weil.normNegOne` of Ô, with ε̄ε = −1. -/
def normNegOneIdele (E : Type*) [Field E] [NumberField E] [IsCMField E] [HasPrimitiveRoot5040 E] :
    (𝔸 E)ˣ := normNegOne.map (MonoidHom.prod 1 (Ô E).subtype.toMonoidHom)

end New

end SpaceOperations

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.HeckeCharacter.Basic
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions
attribute [-simp] _root_.GRHReadable.New.G.adeleMatrix_neg _root_.GRHReadable.New.G.adeleMatrix_reindex _root_.GRHReadable.New.G.adeleMatrix_sum _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.adeleNorm_algebraMap _root_.GRHReadable.New.adeleNorm_star _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.det_star _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.finIdeleAbs_locIdele _root_.GRHReadable.New.finIdeleAbs_principalIdele _root_.GRHReadable.New.genIndex_algebraMap _root_.GRHReadable.New.ideleAbs_nonneg_and_ne_zero _root_.GRHReadable.New.ideleAbs_pos _root_.GRHReadable.New.ideleAbs_star _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_idem_conjClosure _root_.GRHReadable.New.star_normNegOne_mul_self _root_.GRHReadable.PeriodPair.IsIsogeny
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Characters of U(1) of a CM field: existence, weights and conjugates

This file studies characters of the idele group and of the unitary group `U(1)` of a CM field `E`.
Here `U(1)(𝔸)` is `unitary (𝔸 E)`, the group of adeles `u` with `u ū = 1`, and `(u : 𝔸 E).fst` and
`(u : 𝔸 E).snd` are the archimedean and finite components of `u`. `New.integralU1 S` denotes the
points with integral finite part that are 1 modulo the places of a finite set `S`. `μ.HasWeight e ψ`
says that `μ(u) = ∏_v u_v^{e(v)} · ∏_w ψ_w(u mod w)` for integral `u` and that `ψ_w = 1` for almost
all `w`.

## Main definitions and results

* `New.AutChar`: continuous unitary characters of `U(1)(𝔸) = {u | u ū = 1}` trivial on the elements
  that come from `E`.
* `New.AdelicU1ClassGroup`, `New.finite_u1_classGroup`: the class group of level `S`, the quotient
  of `U(1)(𝔸)` by the join of the rational points `New.rationalU1` and `New.integralU1 S`, is
  finite.
* `New.AutChar.exists_hasWeight_of_prod_eq_one`: a character of weight `e` and tame part `ψ` exists
  if the formula defining `μ.HasWeight e ψ` is trivial on the integers of `E` of norm one (these
  integers are roots of unity, by `New.pow_torsionOrder_eq_one`).
* `New.AutChar.tameChars`, `New.AutChar.exists_mem_tameChars`,
  `New.AutChar.exists_classGroup_char_eq_of_hasWeight_zero`, `New.AutChar.finite_tameChars`: the
  characters of weight 0 and level `S` are those of the class group, and they are finitely many.
* `New.AutChar.finite_setOf_hasWeight`: there are finitely many characters of a given weight and
  tame part.
* `New.AutChar.HasWeight.exists_conj`: for an automorphism σ of ℂ that permutes the embeddings of
  the CM type, σ ∘ μ on points with archimedean component 1 extends to a character with permuted
  weight and tame part σ ∘ ψ.

Notions from other files:
* `New.𝔸`: The ring ℂ^f × 𝔸_f, one copy of ℂ for each infinite place of E times the ring `𝔸f E` of
  finite adeles (whose units are the finite ideles): the adele ring of E when E is totally complex.
* `New.Ô`: The ring of finite adeles of E that are integral at every finite place.

## Relation to the literature

Known; see `Lib.ClassField.Global.CMSplittingCharacters` for sources.
-/

noncomputable section

/-!
## Hecke characters and characters of U(1), with base change

* `New.HeckeChar`: unitary Hecke characters, trivial on principal ideles.
-/

namespace New

variable (E : Type*) [Field E] [CMType E]
  (G : Type*) [Monoid G] [TopologicalSpace G]

variable {E}
  {R : Type*} [CommMonoid R] [StarMul R] [TopologicalSpace R] [ContinuousMul R] [ContinuousStar R]

/-- The homomorphism sending a unitary Hecke character of E to its restriction to the finite
ideles, with values in ℂ^×. -/
def HeckeChar.finPart : HeckeChar E →* (𝔸f E)ˣ →* ℂˣ :=
  MonoidHom.mk' (fun χ ↦ Circle.toUnits.comp (χ.1.toMonoidHom.comp finIdeleIncl)) (by aesop)

end New

/-!
## Rational and integral points of U(1) and its class group

* `New.integralU1`: the points with integral finite part that are 1 modulo each place of a finite
  set S; an open subgroup (`New.isOpen_integralU1`).
* `New.exists_snd_div_divStar_finIdeleIncl_eq_one`: by Hilbert 90, the finite part of every point is
  y / ȳ for a finite idele y.
* `New.exists_eq_mul_star`, `New.divStar_surjective`: Hilbert 90 for a field with an involution,
  and for the ideles.
-/

/-!
## Characters of given weight and tame part

* `New.AutChar.HasWeight.exists_pow_eq_prod`: a power of a value at a finite idele is algebraic,
  explicitly.
-/

/-! ## Galois conjugates of characters of U(1) -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.LinearAlgebra.HermitianMatrices
attribute [-instance] _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.signMatrix_neg _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Determinants of positive semidefinite matrices, principal minors and hermitian involutions

The file proves inequalities and identities for complex matrices. The norm of a matrix is the `L²`
operator norm, and `≤` between matrices is the positive semidefinite order. It also studies a
hermitian involution `J` and its unitary group `New.U J`, the group of invertible matrices `g` with
`gᴴ * J * g = J`, with real coordinates on skew-hermitian matrices. For signs `ε i = ±1`,
`New.signMatrix ε` is their diagonal matrix and `New.USign ε` its unitary group.

## Main definitions and results

* `New.norm_det_le_norm_det_of_posSemidef`: `0 ≤ P ≤ Q` implies `|det P| ≤ |det Q|`.
* `New.norm_det_sq_le_of_posSemidef`: if the block matrix with rows `(P, A)` and `(B, Q)` is
  positive semidefinite, then `|det A|² ≤ |det P| |det Q|`.
* `New.principalMinor`: the principal minor on the indices satisfying a predicate `p`.
* `New.jacobi_complementary_minor`: Jacobi's theorem, the principal minors of `x⁻¹` from the
  complementary principal minors of `x`.
* `New.IsHermitianInvolution J`: `J` is hermitian and `J * J = 1`. Examples are `1` and the diagonal
  matrices of signs `New.signMatrix ε`.

## Relation to the literature

Known; see `Lib.DiscreteSeries.Haar.TotalMass` for sources.
-/

/-! ## Positive semidefinite matrices -/

/-!
## Principal minors and Jacobi's complementary minor theorem

* `New.principalMinor_eq_det`: the principal minor of `x` on the indices satisfying `p` is the
  determinant of the matrix with the rows of `x` on `p` and those of `1` off `p`. Most identities of
  this section are reduced to determinants in this way.
* `New.U.principalMinor_coe_inv`, `New.U.principalMinor_compl`: inverse and complementary minors in
  `New.USign ε`. This is the group of `g` in `GL n ℂ` with `gᴴ J g = J`, for the diagonal matrix
  `J = New.signMatrix ε` of signs `ε i = ±1`.
-/

namespace New

/-!
## Hermitian involutions and coordinates on skew-hermitian matrices

* `New.skewOfReal`, `New.skewCoords`: real coordinates on skew-hermitian matrices. The `n²`
  coordinates are held in a real `n × n` matrix.
-/

section HermitianInvolution

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Complex

variable {n : Type*} [Fintype n] [DecidableEq n] (J : Matrix n n ℂ) (ε : n → ℤˣ)

instance instIsHermitianInvolutionSignMatrix : IsHermitianInvolution (signMatrix ε) where
  isHermitian := by simp [signMatrix, IsHermitian]
  mul_self := signMatrix_mul_self ε

end HermitianInvolution

/-!
## Norms and determinants in the unitary group of a hermitian involution

* `New.U.norm_det`: the determinant of `g` in `New.U J` has absolute value `1`.
-/

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Fock.Basic
attribute [-instance] _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instBorelSpaceLocField _root_.GRHReadable.New.instBorelSpace𝔸f _root_.GRHReadable.New.instCharZeroLocField _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousStar𝔸f _root_.GRHReadable.New.instCountableFinPlace _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instInvolutiveStarFinPlace _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instLocallyCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instMeasurableSpaceLocField _root_.GRHReadable.New.instMeasurableSpace𝔸f _root_.GRHReadable.New.instMeasureSpaceLocField _root_.GRHReadable.New.instMeasureSpace𝔸f _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instPolishSpace𝔸f _root_.GRHReadable.New.instProperSpaceLocField _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instStarRing𝔸f _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.Filling.frameGram_inv _root_.GRHReadable.New.G.adeleMatrix_fst _root_.GRHReadable.New.G.adeleMatrix_mul _root_.GRHReadable.New.G.adeleMatrix_neg _root_.GRHReadable.New.G.adeleMatrix_one _root_.GRHReadable.New.G.adeleMatrix_reindex _root_.GRHReadable.New.G.adeleMatrix_snd _root_.GRHReadable.New.G.adeleMatrix_sum _root_.GRHReadable.New.Gf.codRestrict_eq_mk _root_.GRHReadable.New.Gf.coe_inv _root_.GRHReadable.New.Gf.coe_mul _root_.GRHReadable.New.Gf.coe_mul_U _root_.GRHReadable.New.Gf.coe_one _root_.GRHReadable.New.Gf.subtype_eq_val _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.signMatrix_neg _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdSpace_embFin _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Heisenberg end GRHReadable.New.Heisenberg
namespace GRHReadable.New.Heisenberg.IsVacuum end GRHReadable.New.Heisenberg.IsVacuum
namespace GRHReadable.New.Heisenberg.OrthogonalSum end GRHReadable.New.Heisenberg.OrthogonalSum
namespace GRHReadable.New.U end GRHReadable.New.U
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The Fock model of the Weil representation of U(ε) at a real place

For signs ε : ι → {±1}, this file builds the Fock model of the Weil representation of the unitary
group U(ε) = `New.USign` ε. The polynomial vectors v_P(x) = P(ζ(x)) exp(−|x|²/2), where ζ =
`New.Fock.holomorphicCoord` ε conjugates the positive coordinates, lie in the Fock space. Products
along splittings of the coordinates and over real places are compatible with polynomial vectors.

## Main definitions and results

* `New.Fock.realMultiplier`, `New.Fock.norm_realMultiplier_le`: the multiplier of the Weil
  representation, the conjugate of the negative minor, is bounded by ‖u‖^{|ι|}.
* `New.Fock.realAction`: the unitary group `U(ε)` acts on the datum in the sense of
  `New.Heisenberg.MultiplierAction`, with multiplier `New.Fock.realMultiplier` (the conjugate
  determinant of the negative block) and cocycle `1`.
* `New.Fock.fockSpace`, `New.Fock.realWeil`, `New.Fock.realHeisenbergOp`, `New.Fock.vacVector`,
  `New.Fock.fockInner`: the space, the Weil representation of U(ε), the Heisenberg action, the
  vacuum, the inner product.
* `New.Fock.polyVector`: the vector v_P(x) = P(ζ(x)) exp(−|x|²/2) of a polynomial P. It lies in the
  Fock space because derivatives of the Heisenberg action on the vacuum produce all polynomials.
* `New.Fock.polyVector_injective`: P ↦ v_P is injective.
* `New.Fock.piTensor`: the product of a family indexed by `T` (the real places), a vector on
  `T × ι`; it is compatible with polynomials and inner products.
* `New.Fock.blockU`, `New.Fock.realWeil_piTensor`: block diagonal unitary matrices act factor by
  factor.

Notions from other files:
* `New.Heisenberg`: A continuous function β on W × W, W a topological abelian group, with values of
  modulus one, multiplicative in each variable, and β(x,x) = 1.
* `New.Fock.normalizedVolume`: Lebesgue measure on `ι → ℂ` divided by `π ^ card ι`.
* `New.principalMinor`: the determinant of the block of a square matrix on the indices that
  satisfy a condition.
* `New.Heisenberg.IsVacuum.modelSubmodule`: The complex subspace of integrable functions v on W
  satisfying the reproducing identity v(x) = ∫ v(y) β(y,x) e(x−y) dμ(y) for every x, where β is the
  bicharacter, e the vacuum and μ the measure.

## Relation to the literature

Known; see `Lib.Weil.Fock.OscillatorPair` for sources.
-/

noncomputable section

/-!
## The real Heisenberg datum and creation and annihilation operators

* `New.Fock.realHeisenberg`, `New.Fock.realVac`: the bicharacter β(x,y) = exp(i Im y*εx) on ℂ^ι and
  the Gaussian exp(−|x|²/2).
* `New.Fock.posProj`, `New.Fock.holomorphicCoord`: the projection on the coordinates of sign +1, and
  the map that conjugates these coordinates.
* `New.Fock.raiseOp`, `New.Fock.lowerOp`, `New.Fock.glOp`: the operators A_a, B_b on polynomials
  (one multiplies by the variable, the other differentiates, according to the sign) and A_a B_b.
-/

section FockBasic

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Complex _root_.MvPolynomial

namespace New.Fock

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (ε : ι → ℤˣ) (x : ι → ℂ) (a b : ι)

/-- For signs ε, the Heisenberg datum on ℂ^ι given by the continuous unit-modulus bicharacter
β(x,y) = exp((y*εx − x*εy)/2) = exp(i Im y*εx). -/
def realHeisenberg : Heisenberg (ι → ℂ) where
  β x y := Complex.exp ((star y ⬝ᵥ signMatrix ε *ᵥ x - star x ⬝ᵥ signMatrix ε *ᵥ y) / 2)
  add_left x x' y := by
    simp [← exp_add, mulVec_add]
    grind
  add_right x y y' := by
    simp [← exp_add, mulVec_add]
    grind
  self_eq_one x := by simp
  norm_eq_one x y := by
    -- The exponent is purely imaginary.
    simp [signMatrix, dotProduct, mulVec_diagonal, norm_exp, Finset.sum_add_distrib, sub_eq_zero]
    grind
  cont := by fun_prop

/-- The function on ℂ^ι sending x to exp(−|x|²/2). -/
def realVac : ℂ := Complex.exp (-(star x ⬝ᵥ x) / 2)

/-- The diagonal complex matrix P₊ with entry 1 where ε_i = 1 and 0 elsewhere; for −ε it is the
projection P₋ on the negative coordinates. -/
def posProj : Matrix ι ι ℂ := diagonal fun i ↦ if ε i = 1 then 1 else 0

/-- For signs ε and x in ℂ^ι, the vector whose i-th coordinate is the conjugate of xᵢ if εᵢ = 1
and xᵢ otherwise. -/
def holomorphicCoord : (ι → ℂ) →L[ℝ] ι → ℂ :=
  (1 +
    mulVecBilin ℝ ℝ (posProj ε) * ((starL' ℝ).toLinearEquiv.toLinearMap - 1)).toContinuousLinearMap

lemma holomorphicCoord_eq : holomorphicCoord ε x = fun i : ι ↦
  if ε i = 1 then star x i else x i := by
  aesop (add simp [holomorphicCoord, posProj]) (add simp mulVec_diagonal)

/-- For signs ε and index a, the linear operator on complex polynomials: multiplication by X_a
if ε_a = 1, otherwise −∂/∂X_a. -/
def raiseOp : MvPolynomial ι ℂ →ₗ[ℂ] MvPolynomial ι ℂ :=
  if ε a = 1 then .mulLeft ℂ (X a) else -(pderiv a).toLinearMap

/-- For signs ε and index a, the linear operator on complex polynomials: ∂/∂X_a if ε_a = 1,
otherwise multiplication by X_a. -/
def lowerOp : MvPolynomial ι ℂ →ₗ[ℂ] MvPolynomial ι ℂ :=
  if ε a = 1 then (pderiv a).toLinearMap else LinearMap.mulLeft ℂ (X a)

/-- For signs ε and x in ℂ^ι, the operator Σᵢ (conj(ζᵢ(x))·Xᵢ − ζᵢ(x)·∂/∂Xᵢ) on complex
polynomials, where ζ = `holomorphicCoord ε`, written through `raiseOp` and `lowerOp`. It is the
derivative dρ(x) of the Heisenberg action on polynomial vectors
(`New.Fock.hasDerivAt_realHeisenbergOp`). -/
def heisenbergDeriv : MvPolynomial ι ℂ →ₗ[ℂ] MvPolynomial ι ℂ :=
  ∑ i : ι, (x i • raiseOp ε i - star (x i * ε i) • lowerOp ε i)

end New.Fock

end FockBasic

/-!
## Positive and negative projections and the real multiplier

Matrix facts for the unitary group U(ε) = `New.USign` ε of the diagonal matrix of signs ε.
P₊ = `New.Fock.posProj` ε is the projection on the positive coordinates, and P₋ = 1 − P₊ the
projection on the negative coordinates.

* `New.Fock.signMatrix_eq_posProj_sub`: the matrix of signs is P₊ − P₋.
* `New.Fock.principalMinor_sign_eq_det`: the minor on the negative indices is det(P₊ + P₋u).
* `New.Fock.norm_realMultiplier_le`: the multiplier, the conjugate of that minor, is at most
  ‖u‖^{|ι|}.
-/

section FockSignProjections

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Fintype _root_.Matrix.Norms.L2Operator

namespace New.Fock

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ} (u : USign ε)

lemma posProj_mul_posProj : posProj ε * posProj ε = posProj ε := by
  simp [posProj]

omit [Fintype ι] in
lemma conjTranspose_posProj : (posProj ε)ᴴ = posProj ε := by
  simp [posProj]

omit [Fintype ι] in
lemma conjTranspose_signMatrix : (signMatrix ε)ᴴ = signMatrix ε := by
  simp [signMatrix]

/-- The projection P₊ is idempotent and Hermitian, and the matrix of signs is Hermitian: the three
facts `posProj_mul_posProj`, `conjTranspose_posProj` and `conjTranspose_signMatrix` together. -/
@[simp]
lemma posProj_mul_self :
    posProj ε * posProj ε = posProj ε ∧
    (posProj ε)ᴴ = posProj ε ∧
    (signMatrix ε)ᴴ = signMatrix ε :=
  ⟨posProj_mul_posProj, conjTranspose_posProj, conjTranspose_signMatrix⟩

omit [Fintype ι] in
theorem signMatrix_eq_posProj_sub : signMatrix ε = posProj ε - (1 - posProj ε) := by
  -- Both sides are diagonal; compare the entries where εᵢ = 1 and where εᵢ = -1.
  rw [signMatrix, posProj, ← diagonal_one, diagonal_sub, diagonal_sub]
  congr 1
  funext i
  rcases Int.units_eq_one_or (ε i) with h_sign | h_sign <;> simp [h_sign]

end New.Fock

end FockSignProjections

/-!
## The Gaussian vacuum

* `New.Fock.beta_mul_realVac`: the translated Gaussian is the reproducing kernel `exp (ζ(y)* ζ(x))`
  times two Gaussians, where `ζ = New.Fock.holomorphicCoord ε` conjugates the positive coordinates.
* `New.Fock.integral_exp_holomorphicCoord`: the reproducing formula for exponentials, a Gaussian
  integral.
* `New.Fock.isVacuum_realVac`: the Gaussian is a vacuum, by these two formulas.
-/

section FockVacuum

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.Complex _root_.ComplexOrder _root_.GRHReadable.Finset _root_.Finset _root_.MvPolynomial

namespace New.Fock

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ}

/-- For the Gaussian e and the real bicharacter β of signs ε, β(y,x) e(x − y) = e(x) e(y)
exp(conj ζ(y) · ζ(x)), with ζ = `New.Fock.holomorphicCoord` ε the holomorphic coordinates. -/
lemma beta_mul_realVac (x y : ι → ℂ) :
    (realHeisenberg ε).β y x * realVac (x - y) =
      realVac x * realVac y * exp (star (holomorphicCoord ε y) ⬝ᵥ holomorphicCoord ε x) := by
  -- Both sides are exponentials; the exponents agree coordinate by coordinate.
  have h_exponent :
      (star x ⬝ᵥ signMatrix ε *ᵥ y - star y ⬝ᵥ signMatrix ε *ᵥ x) / 2 +
          -(star (x - y) ⬝ᵥ (x - y)) / 2 =
        -(star x ⬝ᵥ x) / 2 + -(star y ⬝ᵥ y) / 2 + star (holomorphicCoord ε y) ⬝ᵥ holomorphicCoord ε
          x := by
    simp [posProj, dotProduct, signMatrix_eq_posProj_sub, sub_mulVec, mulVec_diagonal,
      ← sum_sub_distrib, sum_div, ← sum_neg_distrib, ← sum_add_distrib, holomorphicCoord_eq]
    grind [conj_conj]
  simp only [realHeisenberg, realVac, ← exp_add]
  rw [h_exponent]

/-- For every real C, the function u ↦ exp(C‖u‖) exp(−|u|²/2) on ℂ^ι, with ‖u‖ the maximum norm
and |u| the Euclidean norm, is integrable for the normalised Lebesgue measure
`New.Fock.normalizedVolume`. -/
lemma integrable_exp_mul_realVac (C : ℝ) :
    Integrable (fun u : ι → ℂ ↦ Real.exp (C * ‖u‖) * ‖realVac u‖) (normalizedVolume ι) := by
  -- The wider Gaussian `exp (-|u|² / 4)` is integrable, since its integral is not zero.
  have h_accretive : (scalar ι (4⁻¹ : ℂ)).IsAccretive := by norm_num [IsAccretive]
  have h_gauss : ∫ u : ι → ℂ, exp (-(star u ⬝ᵥ scalar ι (4⁻¹ : ℂ) *ᵥ (u - 0))) ∂normalizedVolume ι =
      (scalar ι (4⁻¹ : ℂ)).det⁻¹ :=
    integral_gauss h_accretive 0
  have h_int : Integrable (fun u : ι → ℂ ↦ exp (-(4⁻¹ * star u ⬝ᵥ u))) (normalizedVolume ι) := by
    simpa using Integrable.of_integral_ne_zero (h_gauss.trans_ne (by simp))
  refine (h_int.norm.const_mul (C ^ 2).exp).mono' (by fun_prop [realVac]) (.of_forall fun u ↦ ?_)
  -- As `realVac u = exp (-|u|² / 2)`, the bound on exponents `C ‖u‖ - |u|² / 2 ≤ C² - |u|² / 4`
  -- follows from `C ‖u‖ ≤ C² + ‖u‖² / 4 ≤ C² + |u|² / 4` (sup norm against Euclidean norm).
  have h_exponent_le : C * ‖u‖ - (star u ⬝ᵥ u).re / 2 ≤ C ^ 2 - 4⁻¹ * (star u ⬝ᵥ u).re := by
    linarith [norm_sq_le_re_star_dotProduct_self u, sq_nonneg (‖u‖ - 2 * C)]
  calc
    ‖Real.exp (C * ‖u‖) * ‖realVac u‖‖ = Real.exp (C * ‖u‖ - (star u ⬝ᵥ u).re / 2) := by
      simp [realVac, norm_exp, ← Real.exp_add, neg_div, ← sub_eq_add_neg]
    _ ≤ Real.exp (C ^ 2 - 4⁻¹ * (star u ⬝ᵥ u).re) := Real.exp_le_exp.mpr h_exponent_le
    _ = Real.exp (C ^ 2) * ‖exp (-(4⁻¹ * star u ⬝ᵥ u))‖ := by
      simp [norm_exp, ← Real.exp_add, ← sub_eq_add_neg]

/-- The reproducing formula of Fock space for an exponential. With ζ = `New.Fock.holomorphicCoord` ε
z and F(ζ) = exp(c · ζ), the integral of F(ζ) exp(conj ζ · ζ₀) exp(−|z|²) over z in ℂ^ι, for the
normalised Lebesgue measure `New.Fock.normalizedVolume`, is F(ζ₀). A case of Bargmann's reproducing
formula for entire functions (Folland, *Harmonic Analysis in Phase Space*). -/
lemma integral_exp_holomorphicCoord (c ζ₀ : ι → ℂ) :
    ∫ z : ι → ℂ, exp (c ⬝ᵥ holomorphicCoord ε z) * exp (star (holomorphicCoord ε z) ⬝ᵥ ζ₀) * exp
      (-(star z ⬝ᵥ z))
      ∂normalizedVolume ι = exp (c ⬝ᵥ ζ₀) := by
  -- The exponent is `z* p + q z - z* z`, where `p` and `q` take their coordinates from `c` and `ζ₀`
  -- according to the sign. In the variable `w = z - conj q` it is `q p - w* (w - (p - conj q))`.
  let p : ι → ℂ := fun i ↦ if ε i = 1 then c i else ζ₀ i
  let q : ι → ℂ := fun i ↦ if ε i = 1 then ζ₀ i else c i
  have h_exponent (z : ι → ℂ) :
      c ⬝ᵥ holomorphicCoord ε z + star (holomorphicCoord ε z) ⬝ᵥ ζ₀ + -(star z ⬝ᵥ z) =
        c ⬝ᵥ ζ₀ + -(star (z - star q) ⬝ᵥ 1 *ᵥ (z - star q - (p - star q))) := by
    simp only [dotProduct, one_mulVec, ← sum_neg_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    by_cases h_sign : ε i = 1 <;> simp [p, q, holomorphicCoord_eq, h_sign] <;> ring
  have h_gauss :
      ∫ z : ι → ℂ, exp (-(star (z - star q) ⬝ᵥ 1 *ᵥ (z - star q - (p - star q)))) ∂normalizedVolume
        ι =
        (1 : Matrix ι ι ℂ).det⁻¹ :=
    (integral_sub_right_eq_self _ (star q)).trans
      (integral_gauss PosDef.one.isAccretive (p - star q))
  simp_rw [← exp_add, h_exponent, exp_add, integral_const_mul, h_gauss, det_one, inv_one, mul_one]

/-- The Gaussian `New.Fock.realVac` is a vacuum for the Heisenberg datum `New.Fock.realHeisenberg ε`
and the normalised measure `New.Fock.normalizedVolume`. -/
instance isVacuum_realVac : (realHeisenberg ε).IsVacuum (normalizedVolume ι) realVac := by
  have h_cont : Continuous (realVac : (ι → ℂ) → ℂ) := by fun_prop [realVac]
  refine
    { cont := h_cont
      apply_zero := by simp [realVac]
      apply_neg := by simp [realVac]
      conj_apply := by simp [star_dotProduct_self_eq_sum, ← exp_conj, map_ofNat, realVac]
      twisted_conv := fun y x ↦ ?_
      integrable := (integrable_exp_mul_realVac 0).mono' h_cont.aestronglyMeasurable (by simp) }
  -- The integrand is `realVac z` times the value at `x` of the vacuum translated by `y`, then by
  -- `z`. Two uses of the kernel formula turn it into the integrand of the reproducing formula for
  -- the function `ζ ↦ exp (conj ζ(y) · (ζ(x) - ζ))`, whose value at `ζ(x)` is `1`.
  have h_beta (z : ι → ℂ) : (realHeisenberg ε).β z y * (realHeisenberg ε).β (z + y) x =
      (realHeisenberg ε).β z x * (realHeisenberg ε).β y (x - z) := by
    rw [sub_eq_add_neg, Heisenberg.add_left, Heisenberg.add_right, Heisenberg.beta_neg_right]
    ring
  have h_integrand (z : ι → ℂ) :
      realVac z * ((realHeisenberg ε).β z y *
        ((realHeisenberg ε).β (z + y) x * realVac (x - (z + y)))) =
        realVac y * realVac x * exp (star (holomorphicCoord ε y) ⬝ᵥ holomorphicCoord ε x) *
          (exp (-star (holomorphicCoord ε y) ⬝ᵥ holomorphicCoord ε z) *
            exp (star (holomorphicCoord ε z) ⬝ᵥ holomorphicCoord ε x) * exp (-(star z ⬝ᵥ z))) := by
    calc
      _ = realVac z * (realHeisenberg ε).β z x *
        ((realHeisenberg ε).β y (x - z) * realVac (x - z - y)) := by
        rw [← mul_assoc ((realHeisenberg ε).β z y), h_beta, sub_add_eq_sub_sub]
        ring
      _ = realVac z * realVac y * ((realHeisenberg ε).β z x * realVac (x - z)) *
            exp (star (holomorphicCoord ε y) ⬝ᵥ holomorphicCoord ε (x - z)) := by
        rw [beta_mul_realVac]
        ring
      _ = _ := by
        have h_sq : exp (-(star z ⬝ᵥ z)) = realVac z * realVac z := by
          rw [realVac, ← exp_add, add_halves]
        rw [beta_mul_realVac, map_sub, dotProduct_sub, sub_eq_add_neg, exp_add, neg_dotProduct,
          h_sq]
        ring
  simp_rw [h_integrand, integral_const_mul, integral_exp_holomorphicCoord, mul_assoc, ← exp_add,
    neg_dotProduct, add_neg_cancel, exp_zero, mul_one]

@[simp]
lemma norm_holomorphicCoord (y : ι → ℂ) : ‖holomorphicCoord ε y‖ = ‖y‖ ∧ ∀ i : ι,
  ‖holomorphicCoord ε y i‖ = ‖y i‖ := by
  simp [norm, apply_ite, holomorphicCoord_eq]

omit [DecidableEq ι] in
/-- A complex polynomial P in the variables ι grows at most exponentially: there are k in ℕ and C
in ℝ with ‖P(l)‖ ≤ |C| exp(k ‖l‖) for every l in ℂ^ι, where ‖l‖ is the maximum norm. -/
lemma exists_norm_eval_le_exp (P : MvPolynomial ι ℂ) :
    ∃ (k : ℕ) (C : ℝ), ∀ l : ι → ℂ, ‖eval l P‖ ≤ |C| * Real.exp (k * ‖l‖) := by
  -- Take `k` the sum of the degrees in the variables, `C` the sum of the norms of the coefficients.
  refine ⟨∑ i, P.degreeOf i, ∑ d ∈ P.support, ‖P.coeff d‖, fun l ↦ ?_⟩
  -- Each monomial is at most `exp ‖l‖ ^ k`, as `‖l i‖ ≤ exp ‖l‖` and `1 ≤ exp ‖l‖`.
  have h_coord (i : ι) : ‖l i‖ ≤ Real.exp ‖l‖ := by
    grw [norm_le_pi_norm l, lt_add_one ‖l‖, Real.add_one_le_exp]
  have h_mono (d : ι →₀ ℕ) (hd_support : d ∈ P.support) :
      ∏ i, ‖l i‖ ^ d i ≤ Real.exp ‖l‖ ^ ∑ i, P.degreeOf i := by
    grw [← prod_pow_eq_pow_sum, h_coord, P.monomial_le_degreeOf _ hd_support]
    simp
  calc
    ‖eval l P‖ ≤ ∑ d ∈ P.support, ‖P.coeff d‖ * ∏ i, ‖l i‖ ^ d i := by
      simpa [eval_eq', norm_prod] using
        norm_sum_le P.support fun d ↦ P.coeff d * ∏ i, l i ^ d i
    _ ≤ ∑ d ∈ P.support, ‖P.coeff d‖ * Real.exp ‖l‖ ^ ∑ i, P.degreeOf i := by
      gcongr with d hd_support
      exact h_mono d hd_support
    _ ≤ _ := by grw [← sum_mul, ← le_abs_self, Real.exp_nat_mul]

end New.Fock

end FockVacuum

namespace New.Fock

/-!
## Unitary action on the real Heisenberg datum and sums of data

* `New.Fock.realCoordSum`: a splitting of the index set splits the datum and the Gaussian.
* `New.Fock.realAction`: the unitary group U(ε) acts on the datum, with multiplier
  `New.Fock.realMultiplier` and trivial cocycle; the cocycle identity is
  `New.Fock.realMultiplier_mul_integral_eq_one`, a Gaussian integral on ℂ^ι × ℂ^ι.
-/

section FockAction

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.Complex _root_.ComplexOrder _root_.GRHReadable.New.U

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

@[simp]
lemma unitary_smul_eq_mulVec {ε : ι → ℤˣ} (g : USign ε) (x : ι → ℂ) : g • x = g.val.val *ᵥ x := rfl

end FockAction

/-!
## Fock space and polynomial vectors

* `New.Fock.fockSpace`, `New.Fock.realWeil`, `New.Fock.realHeisenbergOp`, `New.Fock.vacVector`,
  `New.Fock.fockInner`: the Fock space, the Weil representation of U(ε) and the Heisenberg action
  on it, the vacuum, the inner product.
* `New.Fock.polyVector`, `New.Fock.polyVector_injective`: the vector v_P of a polynomial P, and
  P ↦ v_P is injective.
* `New.Fock.hasDerivAt_realHeisenbergOp`: the derivative of t ↦ `New.Fock.realHeisenbergOp`(tv)v_P
  at 0 is v_Q, where Q is `New.Fock.heisenbergDeriv` ε v P.
-/

section FockSpace

open _root_.Complex _root_.MvPolynomial _root_.GRHReadable.New.Heisenberg _root_.GRHReadable.New.Heisenberg.IsVacuum _root_.GRHReadable.Finset _root_.Finset _root_.Int _root_.Finset.Int

variable {ι : Type _} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ}

/-! ### The Fock space and its operators -/

/-- The Fock space: integrable functions c on ℂ^ι with c(x) = ∫ c(y)β(y,x)e(x−y) dy, under the L¹
norm. Here β is the bicharacter of `New.Fock.realHeisenberg` ε and e is the Gaussian
exp(−|x|²/2). -/
abbrev fockSpace (ε : ι → ℤˣ) : Type _ := Model (realHeisenberg (ι := ι) ε)

/-- For x in ℂ^ι, the Heisenberg operator on the Fock space 𝓕 sending c to z ↦ β(x,z) c(z − x),
where β is the bicharacter of `New.Fock.realHeisenberg` ε. -/
abbrev realHeisenbergOp (x : ι → ℂ) : fockSpace ε →L[ℂ] fockSpace ε := heisenbergOp x

/-- The Gaussian exp(−|x|²/2) regarded as an element of the Fock space. -/
abbrev vacVector : fockSpace ε := vacElem

/-! ### Differentiating the Heisenberg action -/

/-- Let f(z, y) = (f₁, f₂) in ℂ^ι × ℂ be jointly continuous in z in the finite-dimensional space E
and y = (s, x) in ℂ × ℂ^ι, holomorphic in z, with f₁ and f₂ homogeneous in y of degrees 1 and 2 for
real scalars, and let a in E satisfy f(a, (s, x)) = (ζ(x), −|x|²/2), ζ = `New.Fock.holomorphicCoord`
ε. Then the Fock-space-valued integral ∫ P(f₁) exp(f₂) `New.Fock.realHeisenbergOp`(x)
`New.Fock.vacVector` dx, with f at (z, (1, x)) and for `New.Fock.normalizedVolume` (Lebesgue measure
divided by π^card ι), is complex differentiable in z at a. -/
lemma differentiableAt_integral_smul_realHeisenbergOp (ε : ι → ℤˣ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] (P : MvPolynomial ι ℂ)
    (f : E → ℂ × (ι → ℂ) → (ι → ℂ) × ℂ) {a : E}
    (hf_diff : ∀ y : ℂ × (ι → ℂ), Differentiable ℂ fun z : E ↦ f z y)
    (hf_cont : Continuous f.uncurry)
    (hf_base : ∀ y : ℂ × (ι → ℂ), f a y = (holomorphicCoord ε y.2, -(star y.2 ⬝ᵥ y.2) / 2))
    (hf_homog : ∀ (z : E) (r : ℝ) (y : ℂ × (ι → ℂ)),
      f z (r • y) = (r • (f z y).1, r ^ 2 • (f z y).2)) :
    DifferentiableAt ℂ
      (fun z : E ↦
        ∫ x : ι → ℂ, (eval (f z (1, x)).1 P * exp (f z (1, x)).2) •
          realHeisenbergOp x (vacVector : fockSpace ε) ∂normalizedVolume ι)
      a := by
  -- Differentiate under the integral sign in the complex variable `z` near `a`. The integrand is
  -- dominated by `exp (k * ‖x‖)` times a Gaussian of twice the width: on the unit ball its exponent
  -- is close to the one at `a`, and this extends to all `x` by homogeneity.
  have h_eval_cont : Continuous fun l : ι → ℂ ↦ eval l P := P.continuous_eval
  obtain ⟨k, A, h_eval_le⟩ :
      ∃ (k : ℕ) (A : ℝ), ∀ l : ι → ℂ, ‖eval l P‖ ≤ |A| * Real.exp (k * ‖l‖) :=
    exists_norm_eval_le_exp P
  -- The expression below vanishes at `z = a` by `hf_base`, as `holomorphicCoord ε` keeps the norm;
  -- so it is small near `a` (tube lemma).
  have h_small_near_a : ∀ᶠ z in nhds a, ∀ y ∈ Metric.closedBall 0 1,
      k * ‖y.1‖ * (‖(f z y).1‖ - ‖y.2‖) + (f z y - f a y).2.re ∈ Set.Iio 4⁻¹ :=
    (isCompact_closedBall 0 1).eventually_forall_mem _ _ fun y _ ↦ Iio_mem_nhds (by simp [hf_base])
  have h_major_int : MeasureTheory.Integrable
      (fun x : ι → ℂ ↦ |A| * Real.exp 1 * ‖(vacVector : fockSpace ε)‖ *
        (Real.exp (2 * k * ‖(1 / 2 : ℝ) • x‖) * ‖realVac ((1 / 2 : ℝ) • x)‖))
      (normalizedVolume ι) :=
    ((integrable_exp_mul_realVac (2 * k)).comp_smul one_half_pos.ne').const_mul _
  refine (eventually_differentiableAt_integral h_major_int (by fun_prop) ?_).self_of_nhds
  filter_upwards [h_small_near_a] with z hz_small x
  refine ⟨by fun_prop, ?_⟩
  -- Scale `(1, x)` into the unit ball; both terms of `hz_small` are homogeneous of degree two.
  have h_scaled :
      (k * (‖(f z (1, x)).1‖ - ‖x‖) * 2 + (2 * (f z (1, x)).2.re + (star x ⬝ᵥ x).re)) * 4 <
        2 * (1 ⊔ ‖x‖) ^ 2 := by
    have h_abs : |1 ⊔ ‖x‖| = 1 ⊔ ‖x‖ := abs_of_pos (by positivity)
    have h_ball := hz_small ((1 ⊔ ‖x‖)⁻¹ • (1, x))
    rw [hf_homog z, hf_homog a] at h_ball
    simpa [hf_base, norm_smul, sq, field, h_abs] using h_ball
  -- Compare with the exponent of the majorant, where `realVac (x / 2) = exp (-|x|² / 8)`.
  have h_exponent_le :
      k * ‖(f z (1, x)).1‖ + (f z (1, x)).2.re ≤ 1 + k * ‖x‖ - (star x ⬝ᵥ x).re / 8 := by
    have h_sup_sq : (1 ⊔ ‖x‖) ^ 2 ≤ 1 + ‖x‖ ^ 2 := by
      rcases le_total 1 ‖x‖ with h_le | h_le <;> simp [h_le]
    linarith [norm_sq_le_re_star_dotProduct_self x, sq_nonneg ‖x‖]
  calc
    _ = ‖eval (f z (1, x)).1 P‖ * Real.exp (f z (1, x)).2.re * ‖(vacVector : fockSpace ε)‖ := by
      simp [norm_smul, Rep.norm_map, norm_exp]
    _ ≤ |A| * Real.exp (k * ‖(f z (1, x)).1‖ + (f z (1, x)).2.re) *
        ‖(vacVector : fockSpace ε)‖ := by grw [h_eval_le, Real.exp_add, mul_assoc |A|]
    _ ≤ |A| * Real.exp (1 + k * ‖x‖ - (star x ⬝ᵥ x).re / 8) * ‖(vacVector : fockSpace ε)‖ := by
      gcongr
    _ = _ := by
      simp only [mul_right_comm _ ‖(vacVector : fockSpace ε)‖, mul_assoc |A|, realVac, norm_exp,
        ← Real.exp_add]
      congr 3
      simp [norm_smul]
      ring

/-- For v and l in ℂ^ι and ζ = `New.Fock.holomorphicCoord` ε, the value at l of the polynomial
`New.Fock.heisenbergDeriv` ε v P is (conj ζ(v) · l) P(l) − ∑_i ζ_i(v) (∂_i P)(l). -/
lemma eval_heisenbergDeriv (v l : ι → ℂ) (P : MvPolynomial ι ℂ) :
    eval l (heisenbergDeriv ε v P) = star (holomorphicCoord ε v) ⬝ᵥ l * eval l P -
      ∑ i : ι, holomorphicCoord ε v i * eval l (pderiv i P) := by
  simp only [heisenbergDeriv, LinearMap.sum_apply, map_sum, dotProduct, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rcases units_eq_one_or (ε i) with h_sign | h_sign <;>
    simp [h_sign, holomorphicCoord_eq, raiseOp, lowerOp, mul_assoc, neg_add_eq_sub]

/-- If v_P(x) = P(ζ(x))exp(−|x|²/2), ζ = `New.Fock.holomorphicCoord` ε, lies in the Fock space, then
for v in ℂ^ι so does v_Q, Q = ∑_i (conj(ζ_i(v)) X_i − ζ_i(v) ∂_i)P, and v_Q is the derivative at t =
0 of t ↦ `New.Fock.realHeisenbergOp`(tv)v_P, t real. Here `hP_mem` and `h_mem` are the memberships
of v_P and v_Q in `New.Heisenberg.IsVacuum.modelSubmodule`, the subspace that is the Fock space. -/
lemma exists_hasDerivAt_realHeisenbergOp {P : MvPolynomial ι ℂ} (v : ι → ℂ)
    (hP_mem : (fun x : ι → ℂ ↦ eval (holomorphicCoord ε x) P) * realVac ∈ modelSubmodule
      (realHeisenberg ε)) :
    ∃ h_mem : (fun x : ι → ℂ ↦ eval (holomorphicCoord ε x) (heisenbergDeriv ε v P)) * realVac ∈
        modelSubmodule (realHeisenberg ε),
      HasDerivAt
        (fun t : ℝ ↦
          realHeisenbergOp (t • v) ⟨(fun x : ι → ℂ ↦ P.eval (holomorphicCoord ε x)) * realVac,
            hP_mem⟩)
        (⟨(fun x : ι → ℂ ↦ (heisenbergDeriv ε v P).eval (holomorphicCoord ε x)) * realVac, h_mem⟩ :
          fockSpace ε)
        0 := by
  -- The values of `realHeisenbergOp (t • v) u` extend to complex `t`. By
  -- `differentiableAt_integral_smul_realHeisenbergOp` the curve has some derivative `D` in the Fock
  -- space, found by differentiating pointwise.
  set u : fockSpace ε := ⟨(fun x ↦ P.eval (holomorphicCoord ε x)) * realVac, hP_mem⟩
  -- `f t (1, w)` pairs the argument of `P` with the exponent of the Gaussian; the variable `s`
  -- makes the two components homogeneous of degrees `1` and `2`.
  let f (t : ℂ) : ℂ × (ι → ℂ) → (ι → ℂ) × ℂ := fun (s, w) ↦
    (holomorphicCoord ε w + t • s • -holomorphicCoord ε v, -(star w ⬝ᵥ w) / 2 +
      t * s * (star (holomorphicCoord ε v) ⬝ᵥ holomorphicCoord ε w - s * star v ⬝ᵥ v / 2 * t))
  have h_val (t : ℝ) (w : ι → ℂ) :
      realHeisenbergOp (t • v) u w = P.eval (f t (1, w)).1 * (f t (1, w)).2.exp := by
    -- By `heisenbergOp_apply` the left side is `β (t • v) w * u (w - t • v)`; compare the
    -- exponents.
    have h_u : u (w - t • v) = eval (holomorphicCoord ε (w - t • v)) P * realVac (w - t • v) := rfl
    have h_exponent : realVac w * realVac (t • v) *
        exp (star (holomorphicCoord ε (t • v)) ⬝ᵥ holomorphicCoord ε w) = exp (f t (1, w)).2 := by
      simp [star_trivial, f, realVac, ← exp_add]
      ring_nf
    rw [realHeisenbergOp, heisenbergOp_apply, h_u, mul_left_comm, beta_mul_realVac, h_exponent]
    simp [f, sub_eq_add_neg]
  obtain ⟨⟨D, h_mem⟩, hD⟩ :
      ∃ D : fockSpace ε, HasDerivAt (fun t : ℝ ↦ realHeisenbergOp (t • v) u) D 0 := by
    have hf_base (y : ℂ × (ι → ℂ)) :
        f (0 : ℝ) y = (holomorphicCoord ε y.2, -(star y.2 ⬝ᵥ y.2) / 2) := by simp [f]
    have hf_homog : ∀ (t : ℂ) (r : ℝ) (y : ℂ × (ι → ℂ)),
        f t (r • y) = (r • (f t y).1, r ^ 2 • (f t y).2) := by
      simp [star_trivial, f, _root_.funext_iff, field]
    -- The integral is the reproducing formula `integrated_vacElem` for the vector
    -- `realHeisenbergOp (t • v) u`.
    have h_integral (t : ℝ) :
        realHeisenbergOp (t • v) u = ∫ x : ι → ℂ, (eval (f t (1, x)).1 P * exp (f t (1, x)).2) •
          realHeisenbergOp x (vacVector : fockSpace ε) ∂normalizedVolume ι := by
      simp_rw [← h_val, ← Rep.integrated_apply, integrated_vacElem]
    simp_rw [h_integral]
    have h_diff :=
      differentiableAt_integral_smul_realHeisenbergOp ε P f (by fun_prop) (by fun_prop) hf_base
        hf_homog
    -- Restrict the complex derivative of the integral to real `t`.
    exact ⟨_, h_diff.hasDerivAt.scomp (0 : ℝ) (hasDerivAt_id 0).ofReal_comp⟩
  obtain rfl : D = (fun x ↦ (heisenbergDeriv ε v P).eval (holomorphicCoord ε x)) * realVac := by
    funext w
    -- The argument of `P` moves along a line in the direction `-holomorphicCoord ε v`.
    have h_poly : HasDerivAt (fun t : ℂ ↦ eval (f t (1, w)).1 P)
        (-∑ i : ι, holomorphicCoord ε v i * eval (holomorphicCoord ε w) (pderiv i P)) 0 := by
      simpa [f, HasLineDerivAt, mul_comm] using (hasFDerivAt_mvPolynomial_eval P
        (holomorphicCoord ε w)).hasLineDerivAt (-holomorphicCoord ε v)
    -- The exponent is a constant plus `t` times a differentiable function of `t`.
    have h_exp : HasDerivAt (fun t : ℂ ↦ (f t (1, w)).2)
        (star (holomorphicCoord ε v) ⬝ᵥ holomorphicCoord ε w) 0 := by
      have h_diff : DifferentiableAt ℂ (fun t : ℂ ↦
          star (holomorphicCoord ε v) ⬝ᵥ holomorphicCoord ε w - star v ⬝ᵥ v / 2 * t) 0 := by
        fun_prop
      simpa [f] using (hasDerivAt_id' (0 : ℂ)).fun_mul h_diff.hasDerivAt
    -- The product rule for the two factors, at real `t`.
    have h_deriv : HasDerivAt (fun t : ℝ ↦ eval (f t (1, w)).1 P * exp (f t (1, w)).2)
        (eval (holomorphicCoord ε w) (heisenbergDeriv ε v P) * realVac w) 0 := by
      refine (h_poly.mul h_exp.cexp).comp_ofReal.congr_deriv ?_
      simp [f, realVac, eval_heisenbergDeriv]
      ring
    -- By `h_val` this is the derivative of the value of the curve at `w`, which is also `D w`.
    simp_rw [← h_val] at h_deriv
    exact (hD.map_clm (valueAt w)).unique h_deriv
  exact ⟨h_mem, hD⟩

/-! ### The polynomial vectors -/

/-- The linear map P ↦ v_P from complex polynomials to the Fock space, v_P(x) = P(ζ(x))exp(−|x|²/2),
where ζ(x)_i is x̄_i at positive and x_i at negative coordinates. -/
def polyVector (ε : ι → ℤˣ) : MvPolynomial ι ℂ →ₗ[ℂ] fockSpace ε :=
  LinearMap.codRestrict (modelSubmodule (realHeisenberg ε))
    (LinearMap.pi fun x ↦ (aeval (holomorphicCoord ε x)).toLinearMap.smulRight (realVac x))
    fun P ↦ by
      induction P using induction_on with
      | C c =>
        convert (c • vacVector).2
        ext
        simp
      | add => aesop
      | mul_X P i hP =>
        -- The derivative along `holomorphicCoord ε (Pi.single i c)` is the vector of the polynomial
        -- `conj c • X i * P - c • pderiv i P`, for either sign of `i`. Multiply by `c / 2` and add
        -- the cases `c = 1` and `c = I`: the terms `pderiv i P` cancel.
        have h_deriv (c : ℂ) : (c / 2) • ((fun x : ι → ℂ ↦ eval (holomorphicCoord ε x)
            (heisenbergDeriv ε (holomorphicCoord ε (Pi.single i c)) P)) * realVac) ∈
              modelSubmodule (realHeisenberg ε) :=
          (modelSubmodule _).smul_mem _ (exists_hasDerivAt_realHeisenbergOp _ hP).1
        convert add_mem (h_deriv 1) (h_deriv I)
        ext
        simp_all [heisenbergDeriv, holomorphicCoord_eq, sum_eq_single i]
        split <;> simp_all [units_ne_iff_eq_neg, raiseOp, lowerOp] <;> grind [I_sq]

instance instCoeMvPolynomialComplexFockSpace : Coe (MvPolynomial ι ℂ) (fockSpace ε) := ⟨polyVector ε⟩

/-- The Fock vector v_P = `polyVector ε P` of a complex polynomial P in the variables ι is the
function x ↦ P(ζ(x))·exp(−|x|²/2) on ℂ^ι, where ζ(x) = `holomorphicCoord ε x` has i-th coordinate
x̄ᵢ if εᵢ = 1 and xᵢ otherwise, and exp(−|x|²/2) is `realVac x`. -/
@[simp]
lemma polyVector_apply (P : MvPolynomial ι ℂ) (x : ι → ℂ) :
    polyVector ε P x = eval (holomorphicCoord ε x) P * realVac x :=
  rfl

@[simp]
lemma polyVector_one : polyVector ε 1 = vacVector := by aesop

attribute [irreducible] polyVector

/-- The map P ↦ v_P = `New.Fock.polyVector` ε P from polynomials to the Fock space is injective. -/
@[simp]
lemma polyVector_injective : (⇑(polyVector ε)).Injective := by
  -- `holomorphicCoord ε` is an involution and `realVac` has no zero, so the two polynomials have
  -- the same values.
  refine fun P Q h_eq ↦ MvPolynomial.funext fun x ↦ ?_
  have h_inv : holomorphicCoord ε (holomorphicCoord ε x) = x := by
    ext i
    by_cases h_sign : ε i = 1 <;> simp [holomorphicCoord_eq, h_sign]
  simpa [h_inv, realVac] using congrArg (fun c : fockSpace ε ↦ c (holomorphicCoord ε x)) h_eq

end FockSpace

/-!
## Tensor products over coordinate splittings and real places

* `New.Fock.realBoxProd`: the product of two vectors along a splitting `ι₁ ⊕ ι₂ ≃ ι` of the
  coordinates; on polynomial vectors it multiplies the polynomials
  (`New.Fock.realBoxProd_polyVector`).
* `New.Fock.piTensor`: the product of a family of Fock vectors indexed by a finite type `T`, a
  vector on `T × ι`; `New.Fock.blockU` and `New.Fock.realWeil_piTensor`: block diagonal unitary
  matrices act on such products factor by factor.
-/

section FockTensor

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.Complex _root_.MvPolynomial _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Heisenberg _root_.GRHReadable.New.Heisenberg.IsVacuum _root_.Sum _root_.GRHReadable.New.Heisenberg.OrthogonalSum _root_.Function _root_.Fintype

variable {ι : Type _} [Fintype ι] [DecidableEq ι] {ε}
  {ι₁ ι₂ T : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [Fintype T]
  [DecidableEq T] {ε₁ ε₂} {e : ι₁ ⊕ ι₂ ≃ ι} (he : ε ∘ e = ε₁ ⊕ᵥ ε₂) (u : T → USign ε)
  (v : T → fockSpace ε)

/-- Currying x : α × β → γ and evaluating at a gives the function b ↦ x (a, b). -/
lemma _root_.GRHReadable.MeasurableEquiv.curry_apply_eq {α β γ : Type*} [MeasurableSpace γ]
    (x : α × β → γ) (a : α) : MeasurableEquiv.curry α β γ x a = fun b : β ↦ x (a, b) := rfl

omit [DecidableEq ι] [DecidableEq T] in
/-- The product over T of copies of the measure `New.Fock.normalizedVolume` on ℂ^ι is the image of
`New.Fock.normalizedVolume` on ℂ^(T × ι) under currying. -/
@[local simp]
lemma pi_normalizedVolume :
    Measure.pi (fun _ : T ↦ normalizedVolume ι) =
      (normalizedVolume (T × ι)).map (MeasurableEquiv.curry T ι ℂ) := by
  refine Measure.pi_eq ?_
  simp [normalizedVolume, pow_mul', -inv_pow, Measure.map_smul, measurePreserving_curry.map_eq,
    (MeasurableEquiv.measurable _).aemeasurable, prod_mul_distrib, ← volume_pi_pi]

/-- The continuous multilinear map sending (for signs ε : ι → ℤˣ) a T-indexed family of Fock vectors
v_τ to the product function x ↦ ∏ v_τ(x_τ) in the Fock space on T × ι. -/
def piTensor :
    ContinuousMultilinearMap ℂ (fun _ : T ↦ fockSpace ε) (fockSpace fun p : T × ι ↦ ε p.2) :=
  -- The multilinear map sending `v` to the function `x ↦ ∏ τ, v τ (x (τ, ·))`; it has norm `≤ 1`.
  MultilinearMap.mkContinuous
    (MultilinearMap.codRestrict
      (MultilinearMap.pi fun x : T × ι → ℂ ↦
        MultilinearMap.compLinearMap (MultilinearMap.mkPiAlgebra ℂ T ℂ) fun τ ↦
          (IsVacuum.valueAt (MeasurableEquiv.curry T ι ℂ x τ)).1)
      (IsVacuum.modelSubmodule (realHeisenberg fun p ↦ ε p.2)) fun v ↦ by
        -- Integrability and the reproducing identity hold factor by factor, by Fubini.
        refine ⟨(integrable_map_equiv ..).1
          (pi_normalizedVolume.subst (.fintype_prod fun τ ↦ (v τ).2.1)), ?_⟩
        simpa [realHeisenberg, signMatrix, dotProduct, mulVec_diagonal, sum_prod_type, realVac,
          ← integral_fintype_prod_eq_prod, prod_mul_distrib, ← exp_sum, ← sum_div,
          integral_map_equiv] using! fun _ ↦ congr(∏ τ, $((v τ).2.2 _)))
    1 fun v ↦ by
      simp [norm_eq_integral_norm, integral_map_equiv, ← integral_fintype_prod_eq_prod, ← norm_prod,
        MeasurableEquiv.curry_apply_eq]
      rfl

@[simp]
lemma piTensor_apply (x : T × ι → ℂ) : piTensor v x = ∏ τ : T, v τ (x ⟨τ, ·⟩) := rfl

/-- The ring homomorphism sending a T-indexed family of complex ι × ι matrices to the block
diagonal matrix with rows and columns indexed by T × ι. -/
abbrev blockMatrix : (T → Matrix ι ι ℂ) →+* Matrix (T × ι) (T × ι) ℂ :=
  (reindexRingEquiv ℂ (Equiv.prodComm ι T)).toRingHom.comp (blockDiagonalRingHom ι T ℂ)

/-- For a family u of elements of the unitary group U(ε) (matrices g with gᴴ diag(ε) g = diag(ε)),
the block diagonal matrix B with blocks u_τ satisfies Bᴴ J B = J for the diagonal sign matrix J
with entry ε_i at (τ, i). -/
lemma blockMatrix_preserves_signMatrix :
    (blockMatrix fun τ : T ↦ (u τ).val.val)ᴴ * signMatrix (fun p : T × ι ↦ ε p.2) *
        blockMatrix (fun τ : T ↦ (u τ).val.val) =
      signMatrix fun p : T × ι ↦ ε p.2 := by
  -- Apply the ring homomorphism `blockMatrix` to the unitarity relations of the blocks.
  have h_blocks : (fun τ : T ↦ (u τ).val.valᴴ * signMatrix ε * (u τ).val.val) =
      fun _ ↦ signMatrix ε := funext fun τ ↦ (u τ).prop
  simpa [blockMatrix, ← submatrix_mul_equiv (e₂ := .prodComm ..), -Equiv.coe_prodComm,
    signMatrix, comp_def] using congrArg blockMatrix h_blocks

attribute [local simp] signMatrix in
/-- The homomorphism from U(ε)^T to the unitary group of the signs (τ, i) ↦ ε_i on T × ι, by
block diagonal matrices. -/
@[simps! apply_coe_val]
def blockU : (T → USign ε) →* USign fun p : T × ι ↦ ε p.2 :=
  MonoidHom.mk'
    (fun u ↦ U.of IsHermitianInvolution.isUnit (blockMatrix fun τ ↦ u τ)
      (blockMatrix_preserves_signMatrix u))
    fun _ _ ↦ Subtype.ext (Units.ext (map_mul ..))

end FockTensor

end New.Fock

end
end GRHReadable
end


