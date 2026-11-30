-- Prove2me | solution 1 for RandomDimReduction.Channel.concreteSchur_correctness
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:40:06.215658+00:00
-- url     : https://prove2.me/submissions/365dca46-b479-48d7-979d-62eabd08ad45

import Definitions.hex_16.hex_b8.Def_RDR_Implementation_Data
import Lean
import Definitions.hex_02.hex_d8.Def_GTAlternating_Bases_Model
import Definitions.hex_c0.hex_d2.Def_OAI_RepresentationTheory_Saxl_PieriRestriction
import Definitions.hex_7f.hex_00.Def_OAI_RepresentationTheory_Saxl_Polytabloid
import Definitions.hex_36.hex_a8.Def_OAI_RepresentationTheory_Saxl_SpechtSubmodule
import Definitions.hex_c4.hex_e4.Def_OAI_RepresentationTheory_Saxl_TableauTransport
import Definitions.hex_ae.hex_fb.Def_QAlgorithms_Defs_Classical
import Definitions.hex_25.hex_20.Def_QAlgorithms_Defs_TensorPermutationRepresentations
import Definitions.hex_8a.hex_1e.Def_RDR_HookContent_Forward
import Definitions.hex_02.hex_e2.Def_RandomDimReduction_Channel_Algorithm
import Definitions.hex_25.hex_26.Def_RandomDimReduction_Channel_Circuits
import Definitions.hex_d2.hex_f3.Def_RandomDimReduction_Channel_Diamond
import Definitions.hex_5e.hex_b9.Def_RandomDimReduction_Channel_Moment
import Definitions.hex_3a.hex_04.Def_RandomDimReduction_Channel_Representations
import Definitions.hex_52.hex_05.Def_RandomDimReduction_Channel_Schur
import Definitions.hex_32.hex_60.Def_RandomDimReduction_Channel_Tensor
import Definitions.hex_f5.hex_95.Def_WildeQIT_EntBreaking_IsQuantumChannel
import Lean.Elab.Tactic.Omega
import Mathlib
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Combinatorics.Young.SemistandardTableau
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Chain
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Iterate
import Mathlib.Data.List.Lex
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Real.Basic
import Mathlib.GroupTheory.Coxeter.Basic
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.Perm.Support
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Logic.Equiv.Sum
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.WithBot
import Mathlib.RepresentationTheory.Character
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RepresentationTheory.Maschke
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Theorems.hex_d3.hex_f1.Thm_KWSpectrum_Estimator_eq_20
import Theorems.hex_29.hex_dd.Thm_KWSpectrum_Estimator_eq_2_4_projections
import Theorems.hex_46.hex_77.Thm_OAI_Saxl_irreducible_equiv_specht
import Theorems.hex_29.hex_c3.Thm_OAI_Saxl_pieri_strip_restriction
import Theorems.hex_23.hex_9b.Thm_OAI_Saxl_polytabloid_rowWord
import Theorems.hex_5b.hex_bd.Thm_OAI_Saxl_specht_irreducible
import Theorems.hex_65.hex_af.Thm_OAI_Saxl_specht_rows_of_hom
import Theorems.hex_2b.hex_95.Thm_QAlgorithms_Papers_Independent_Extend50_P31_irreducible_twirl
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
import Theorems.hex_49.hex_81.Thm_QAlgorithms_Papers_Independent_Next46_P26_hookLengthFormula
import Theorems.hex_32.hex_3f.Thm_QAlgorithms_Papers_Independent_Renew46_P26_lemma_5_4
import Theorems.hex_24.hex_be.Thm_QAlgorithms_Papers_Independent_Renew46_P26_local_yjm_relations
import Theorems.hex_59.hex_7c.Thm_RandomDimReduction_Channel_HookContent_hookContent_uniform
import Theorems.hex_86.hex_c7.Thm_RandomDimReduction_Channel_exists_unitaryCircuit
import Theorems.hex_bd.hex_33.Thm_RandomDimReduction_Channel_lemma_B_1
import Theorems.hex_80.hex_37.Thm_RandomDimReduction_Channel_lemma_B_2
import Theorems.hex_ac.hex_11.Thm_RandomDimReduction_Channel_spechtModel_properties
import Theorems.hex_32.hex_47.Thm_RandomDimReduction_Channel_theorem_5_3
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open RandomDimReduction.Channel renaming inclusionMatrix → aa,registerFiberEmbedding → ag,basisPermutationUnitary → ah,implementationDataWidth → ai,basisColumn → ak,flattenHookGrid → al,fourierArenaWidth → ao,inductionPhysicalWidth → aq,evaluateReversibleProgram → ar,horizontalStripDownProbability → av,implementationSeededWidth → aw,stripTableauCoefficient → ax,successorCandidateWidth → ay,AlphabetStripMultiplicity → aB,stripRowWidth → aC,wordCosetWidth → aD,ImplementationChoice → aE,implementationSeedWidth → aF,stripChainPositionColor → aG,tableauOutputInitWidth → aH,finiteWireEncoding → aI,attachBits → aJ,youngTableauCoordinates → aK,embeddingCircuit → aL,weightIndexEncoding → aM,permutationPrefixArray → aN,flagControlledUnitary → aO,liftWireMatrix → aP,prefixYoungTableau → aQ,splitSelected_attachBits → aR,Unselected → aS,HorizontalStripChain → aT,splitSelected → aU,fourierInductionSelection → aV,groupBinaryEncoding → aW,youngFiniteUnitary → aX,fourierStageWord → aY,zeroPadEmbedding → aZ,stabilizerArenaWidth → a0,probabilityRotationAngle → a1,successorAssemblyWidth → a2,registerControlledUnitary → a3,ImplementationChoiceSpace → a4,stripChainWeights → a5,inclusionMatrix_isometry → a6,fourierArrayMovePermutation → a7,gridSuccessorShape → a8,uniformAmplitude → a9,fourierStageIndexWord → a_,appendStandardTableau → ba,tableauBitWord → bb,fourierArenaEquiv → bc,shapeStripSynthesis → bd,implementationDataUnitary → bf,youngFiniteTableau → bg,unitaryExtensionMatrix → bh,horizontalStrip_row_corner → bj,schurOutputSpechtBits → bk,stripTableauStepProbability → bl,shapeStripFourierColumns → bm,realRotationUnitary → bn,schurOutputWidth → bo,stripPathArenaWidth → bq,finiteUniformChannel → br,physicalWordBitsEquiv → bs,stabilizerArenaPack → bt,fourierStageWord_at → bu,wordCosetBits → bw,horizontalStripDownWeight → bx,alphabetStripTableauEquiv → bz,stripStepWidth → bA,stripChainVector → bB,horizontalStripIntegerNode → bC,physicalWordEmbedding → bD,fourierNormalization → bE,implementationWordWidth → bF,implementationJointWidth → bH,implementationDataInput → bI,SortedBoundedWordBits → bJ,fourierShapeCopyPermutation → bK,computedXorWireMap → bO,fourierMultiplicityEmbedding → bP,implementationDataChannel → bQ,shiftedRowLength → bR,youngFiniteAppendEmbedding → bT,sharedInputSelection → bU,stripPieriMatrix → bV,stripChainBase → bW,reversibleOpEquiv → bX,lastCosetEquiv → bY,sortedBoundedOrbitMap → bZ,youngFourierMatrix → b0,youngInductionMatrix → b1,wordCosetTableauSelection → b2,registerFiber_suffix → b3,registerFiber_prefix → b4,implementationChoiceBound → b5,wordSortedEncoding → b6,shapeStripSchurMatrix → b7,composeCircuit → b8,inductionGlobalInputFrame → b9,boundedCosetFourierEmbedding → b_,stripStepPack → cd,rejectionWidth → ch,sharedOutputSelection → cj,dataLabelBitEmbedding → ck,appendBitsEquiv → cn,negativeShiftedRows → cp,implementationValueWords → cq,fiberIsometry → cr,successorPreparationRegisterWidth → ct,colorWord → cu,twoLevelUnitary → cv,successorUpWidth → cw,fourierArrayEmbedding → cx,labelledColumnMatrix → cy,InductionSourceIndex → cz,stripStepIndexEquiv → cA,naturalHookProduct → cB,implementationSeededUnitary → cC,eraseYoungCorner → cD,fourierCandidateEmbedding → cE,schurOutputIndexBits → cF,booleanComputeProgram → cG,lastTransversal → cK,ColorStabilizer → cL,shapeStripSchurCoordinates → cM,dyadicArctanHorner → cN,YoungPredecessor → cO,shapeStripPhysicalColumn → cP,evaluateReversibleProgram_append → cQ,wireCoordinates → cR,selectedCircuit → cS,fourierQuantumPrefixUnitary → cT,SchurOutputWire → cU,AddableGridCell → cV,youngAppendEmbedding → cW,wordCosetSchurUnitary → cY,stabilizedLinearMap → cZ,schurOutputCosetSelection → c0,youngSpechtBitEncoding → c1,shapeStripBlockFourier → c2,booleanOracleState → c3,rotationHalfFloor → c4,multiplexRotation → c5,liftWireUnitary → c6,injectionState → c7,finiteTensorPermutationRep → c8,physicalWordBits → c_,pairEmbedding → db,castYoungTableau → dc,stripPathArenaPrefix → dd,sigmaFiberEmbedding → df,finiteChannelMixture → dh,youngOrthogonalMatrix → dj,naturalWeightState → dk,rotationParameterInput → dm,youngFiniteBranchMatrix → dn,stripSharedWidth → dq,commonDenominatorWeight → dr,FourierIndex → ds,stripChainPositionColor_lt → dt,youngPredecessorRowEmbedding → dv,stripChainBoundedTableau → dw,shapeStripLabel → dx,boundedCosetRawEmbedding → dy,tableauEncodingIn → dz,commonWeightWidth → dA,TableauFourierHistory → dB,implementationChoiceWords → dD,labelledFourierMultiplicity → dE,inductionGlobalBealsUnitary → dF,youngEdgeCorner → dG,successorIntegerWeights → dH,wordCosetOracleCost → dI,rotationAngleWidth → dJ,candidateDecodeWord → dK,stripWeightWordWidth → dM,padInput → dN,interlacingIntegerDenominator → dO,BlockXorWire → dR,fourTransferSelection → dS,PreparedWireEmbedding → dT,stripColumnRegisterWidth → dU,schurOutputSpechtIndexBits → dV,dataStageBits → dW,colorPrefixRegisterWidth → dX,splitOutput → dZ,partialWeightPreparationFactors → d0,implementationSeedPrimitiveCost → d1,wordCosetStabilizerSelection → d2,schurOutputBits → d3,sigmaPartialTrace → d4,selectedCircuitWire → d6,registerSuffixPermutation → d7,dataInitialLabelEmbedding → d8,youngRestrictedBlock → d9,controlledWireMatrix → d_,YoungInductionOutput → ed,PrefixColorFiber → ee,inductionGlobalOutputColumn → ef,tableauOutputProcessorCircuitCost → eg,naturalCellBits → eh,inductionConjugatorAt → ek,reindex_mul → el,fourierClassicalPrefixUnitary → en,basisPermutationUnitary_apply → eo,rotationParameterProgram → es,gridSuccessor → eu,dataPrimitiveCircuitCost → ew,stripPhysicalColor → ey,stripChainTableau → ez,multiplicityLeftMatrix → eD,isometryPairMatrix → eE,dataFlagProcessorSelection → eF,TableauExtends → eG,ReversibleOp → eH,ImplementationDataWire → eI,relabelSemistandard → eJ,rejectionFailure → eK,inductionTagWord → eL,finiteFourierMatrix → eM,packFour → eN,finiteComputedXorMap → eO,candidateTransferBooleanCost → eP,blockTargetSelection → eQ,alphabetStripWeylCoordinates → eR,stabilizerPrepSelection → eT,dataHighWordPermutation → eV,naturalEliminationFactors → eW,blockXorPack → eX,productFiberEmbedding → eY,hornerLoopProgram → e4,colorPrefixWeight → e5,shapeStripMatrix → e6,evaluateReversibleProgram_cons → e7,dataRawSelection → e8,unitaryBasisChannel → e9,stripArenaPreparedVector → e_,schurOutputColumnInput → fa,rotationAngleBooleanCost → fb,orthogonalIsometrySwap → fe,fourierMoveCandidateWire → ff,fixedRightBasisEmbedding → fh,implementationSampledMultiplicity → fi,youngTableau_coordinate_bound → fj,wordBitsAction → fk,tableauOutputProcessorUnitary → fl,schurOutputPreparationUnitary → fm,inductionControlWord → fo,stabilizerPrefixUnitary → fp,positiveDenominatorWord → fq,packInductionBits → ft,implementationSeededRawSelection → fu,flagWireSelection → fv,dataFullEmbedding → fw,youngMatrixAt → fx,wordCosetPack → fy,stripStepColumnTarget → fA,semistandardThreshold → fB,gridHookWidth → fC,fourierCosetSelection → fD,tableauOutputPreparationData → fE,successorAssemblyCircuitCost → fF,prefixArrayPack → fG,implementationSeededInput → fH,fourierPreparePermutation → fI,appendedRegisterEmbedding → fJ,youngEdge_card → fK,reversibleOpBounded → fL,inductionInputFrame → fM,wordSortPermutationEncoding → fN,tableauWireSelectionIn → fO,stripGridIntegerWeight → fP,stripAlphabetEmbedding → fQ,implementationSeededColumns → fR,permutationArrayWord → fS,liftWireEquiv → fT,inductionGlobalSeedFrame → fU,implementationSeededSpechtSelection → fW,fourierArenaCosetUnitary → fX,completedProbabilityWord → fY,seedBitEmbedding → fZ,fourMidSelection → f0,clearPrefixArray → f1,sumFrameSelection → f3,sandwichLinearMap → f4,prefixPermutation → f5,lehmerPrefixArray → f6,finiteUniformMass → f7,tableauPartner → f8,schurOutputColumnEmbedding → f9,implementationInputChannel → f_,wordCosetTableauStage → ga,wordCosetFourierSplit → gb,stripPathArenaUnitary → gd,fourierIndexStageWord → gf,dataFullBits → gg,stripStepClassicalPermutation → gh,stabilizerPrefixFactors → gj,parameterTwoLevelRotationCost → gk,inductionYoungSizeBound → gl,implementationPhysicalChannel → gm,cosetCoordinateWord → gn,balancedWordUnitary → gp,schurOutputPreparationCircuitCost → gr,tableauFourierHistoryPack → gu,implementationSchurFinish → gv,dimension_extra_bit_bound → gw,stripStepClassicalFactorCost → gx,singleBit → gy,rejectionSample → gz,inductionConjugatorSizeBound → gA,fourierArrayWord → gB,BoundedWordBits → gC,sumFramePack → gD,stripStepCandidateWire → gE,stripAlphabetWord → gF,naturalEliminationStep → gG,fourierStageWord_array → gH,weightEliminationUnitary → gI,tableauCosine → gJ,stripPathArenaPack → gK,implementationJointInput → gL,fourierTableauWire → gM,splitSelected_liftWireEquiv → gN,fourierShapeCopyIndexSource → gO,youngRepresentationAt → gP,inductionTagSelection → gQ,inductionOutputColumn → gR,fourierInductionIndex → gS,tableauBitWord_cell → gT,otherIndices → gU,booleanOutputTarget → gV,rejectionTrials → gW,gateListCircuit → gX,ShapeStripIndex → gY,wordBitSelection → gZ,tableauLocalPair → g0,successorPreparationControlled → g1,stripEndpointRowLengthWord → g2,schurOutputSpechtSelection → g3,schurOutputFormatSelection → g4,inductionGlobalIsometry → g5,implementationJointChannel → g6,fourierArrayWire → g7,FourierWorkIndex → g_,stripZeroCell → hO,wordCosetTableauWire → hZ,selectedWireSumEquiv → h5,prefixArraySelection → h6,implementationChoiceWordsCost → h7,implementationChoiceBound_pos → h8,fourierMoveArrayWire → h9,colorPrefixIndicator → h_,blockTargetEmbedding → ia,wordCosetSchurCircuitCost → ib,fourierQuantumStepUnitary → ic,youngLocalQubitUnitary → ie,suffixWire → ig,stripCleanupPacked → ij,sigmaPairEmbedding → ik,inductionSeedFrame → il,denominatorProduct → ip,dataStageIndexBits → iq,booleanListProgram → ir,sharedPrivateEnvironmentBits → iu,fourierArenaInductionUnitary → iv,candidateTransferPermutation → iw,sigmaMatrixBlock → ix,prefixYoungTableau_cells → iy,inductionFactorSizeBound → iz,youngEdgeCorner_mem → iA,wordSortPermutation → iB,tensorWordDimension → iC,selectCircuitOutput → iD,youngBranchProjection → iE,stripGridWeightFactor → iF,inductionSwapFunction → iG,candidateQuotientWord → iH,TableauOutputInitWire → iI,xorWireEquiv → iJ,wordCosetCleanupPermutation → iL,rationalSqrtFloor → iN,permutationArrayInverseCost → iO,interlacingIntegerNumerator → iP,inductionRestGood → iQ,implementationJointPrimitiveCost → iR,implementationInputWordEmbedding → iS,dataHighWordInput → iT,youngCoordinateGateCost → iU,stabilizerPrimitiveCost → iV,permutationArrayProduct → iW,fourierStageEnvironment → iX,dataControlledProcessor → iY,blockXorBooleanFunction → iZ,implementationSeededCircuitCost → i0,upYoungWordUnitary → i1,successorUpUnitary → i2,successorHookWords → i3,stripCleanupRawEquiv → i4,stripArenaCleanupSelection → i5,selectedCircuitEnvironment → i6,schurOutputGTFormatUnitary → i7,rationalFamilyWeight → i8,permutationArrayLeftDivide → i9,parameterInstruction → i_,parallelXorWireMap → ja,liftWireMatrix_apply → jb,inductionLabelWord → jc,implementationChoicesEquiv → jd,dataDecodedTableau → je,coordinateWordDecode → jf,YoungSuccessor → jg,StripGridInput → jh,StripChainAtLength → ji,mapReversibleOp → jj,blockTargetBits → jk,wordCosetPrimitiveCost → jl,stripStepLamWire → jm,sortedBoundedGroupLeft → jn,schurOutputGTSelection → jq,schurOutputGTFormatCircuitCost → jr,labelledFourierRegroup → jt,inductionOldWord → ju,inductionGlobalJointInputFrame → jv,castYoungTableau_apply → jx,boolean_good_cons_head → jy,wordCosetRecoverCanonical → jz,stripWeightFactorWordCost → jA,stripStepEndpointFunction → jB,naturalPreparationUnitary → jC,stripTableauHistory → jE,rejectionProductMap → jF,injectionSecondWire → jG,inductionIndexValue → jH,dyadicRotationAngle → jI,unflattenHookGrid → jJ,prefixArrayReindexedSelection → jK,inductionLastWord → jL,inductionGlobalCleanSizeBound → jM,implementationDataCircuitCost → jN,hornerInitProgram → jO,fourPrepSelection → jP,boundedWordAction → jQ,stripStepCellEncoding → jR,stabilizerPrefixState → jS,fiberCard → jT,candidateMultipleWord → jU,tableauPairIn → jW,shapeStripPhysicalSector → jX,dyadicAccuracy → jZ,StripActiveRow → j0,tableauOutputInitPermutation → j1,stripStepNuWire → j2,permutationLehmerCoordinates → j3,horizontalStripIntegerWeight → j4,fourierArenaAlgorithmUnitary → j5,cellPairPartner → j6,wireDiscardCircuit → j7,seedFirstBitsEquiv → j8,coherentSeedMatrix → j9,booleanGateProgram → j_,wordSortPermutationCost → ka,wordCosetStabilizerWire → kb,wordCosetFourierUnitary → kc,wordCosetCleanupFactors → kd,unitaryExtension → ke,tableauCellSelection → kg,swapYoungTableau → kh,stripEndpointColumnCost → ki,stripCleanupSumFrame → kj,rotationAngleProgram → kk,rejectionProductGood → kl,rejectionExpectation → km,probabilityAngleBits → kn,padBooleanValues → ko,packInductionTag → kp,intertwinerMultiplicity → kr,inductionOutputFrame → kt,fourierLeftRowMatrix → ku,dataHighWordFunction → kv,dataClassicalOracleCost → kx,cellPairEncoding → ky,multiplicityCoordinateEquiv → kA,matchedFourierCapacity_fits → kB,inductionTableauOutputEquiv → kC,inductionPhysicalIndexEquiv → kD,inductionInputFrame_eq_pack → kE,implementationSeededFactors → kF,implementationChoiceChannel → kG,successorPartialWeightBooleanCost → kH,stripCellWord → kI,upOldTableauWidth → kK,secondCircuitWire → kL,outputEnvironmentSplit → kM,inductionLastWire → kN,inductionGlobalSwapUnitary → kO,encodedNaturalPreparationUnitary → kP,dataTableauPermutation → kQ,basisPermutation_mul_basis → kT,arctanHorner → kU,DenominatorInputs → kV,wirePermutationBits → kW,stripStepGridTarget → kX,stabilizerCosetStep → kY,shapeStripRowAction → kZ,programCleanCircuit → k0,tableauSine → k3,fourierFlagWire → k4,copyWireProgram → k5,stripPathArenaCircuitCost → k6,semistandardThreshold_mem → k7,schurOutputCosetEmbedding → k8,packInductionBits_control → k9,implementationDataFactors → k_,wordPermutationAction → la,wordCosetRawEmbedding → lb,tableauFourierHistory → ld,stripWeightFactorWord → lf,stripGridNodeWordCost → lg,stripColumnControlled → lh,stabilizerPrepareStep → lj,fourierArenaCleanCost → lk,dyadicHypotenuseFloor → ll,dataFlagProcessorWire → ln,conditionalInvolution → lq,candidateQuotientCost → lr,bits_eq_of_colorWords → lu,wordCosetUnitary → lv,tableauFormatWidth → lx,stripRemovedEdge → ly,prefixBitEmbedding → lz,implementationJointCircuitCost → lA,implementationFinalCircuitCost → lB,fourierControlWire → lC,firstCircuitWire → lD,cleanCopyProgram → lE,angleFinishProgram → lF,tableauContentDifference → lI,stripPathStepCircuitCost → lJ,reversibleProgramCircuit → lK,prefixPadBits → lL,inductionTransversalWord → lM,inductionSwapBooleanCost → lN,booleanControlledCircuit → lO,xorTargetPermutation → lP,wordCosetCanonicalPermutation → lQ,truncateYoungTableau → lR,tableauCanSwap → lS,successorCandidateWidth_bound → lT,stripStepClassicalCircuitCost → lU,schurOutputCosetPack → lV,rotationTangentFloor → lW,restrictCircuitInput → lX,packInductionBits_at → lY,orthogonalSwapFamily → lZ,inductionControlWire → l0,hookRowMask → l1,hookColMask → l2,denominatorProductBooleanCost → l3,dataValidPermutation → l4,dataShapePermutation → l5,cellPairCosine → l6,basisPermutation_mul → l7,WordCosetFiber → l8,wordCosetFourierPack_at → l9,stripEndpointColumnWord → ma,lastCosetAssemble → mc,hornerStepProgram → md,effectiveSecondInput_lt → me,controlledUnitary → mf,commonWeightWords → mg,tableauOutputInitCircuitCost → mh,stripUpperNodes → mi,shapeStripMultiplicityAction → ml,partialWeightPreparationStep → mm,oneHotWord → mn,fourierArenaAlgorithmFactors → mo,colorWordPrefix → mr,stripFrameWireEquiv → mv,sharedRegisterWidth → mw,dataSpechtSelection → mx,candidateEncodeWord → my,booleanControlInput → mz,tableauGridBooleanCost → mC,stripIntegerWeightWord → mD,stabilizerPrefixCircuitCost → mE,shapeStripFixedMultiplicity → mF,permutationArrayProductCost → mG,notWireEquiv → mH,liftWireEquiv_selected → mI,inductionTagIndexEquiv → mJ,inductionGlobalFactors → mK,denominatorProductWord → mL,candidateRemainderWord → mM,TableauDifferenceInput → mP,successorMask → mQ,rationalFloor → mR,cosetLastWord → mS,wordCosetFactors → mT,stripStepRowWire → mU,stripStepColWire → mV,fourierLabelWire → mX,wordCosetDividePermutation → m0,stripPartialWeightWordCost → m2,stripChainCuts → m3,schurShapeGrid → m4,schurHighLabelFlag → m5,pairRadius → m6,inductionSeedFrame_eq_pack → m8,inductionLabelWire → m9,implementationJointUnitary → m_,fourierShapeCopyAt → nb,extendAdjacent → nc,cellCoordinateBits → nd,RejectionSeedWidth → ng,wordCosetRawSelection → nh,tableauFourierRecover → ni,tableauCoordinateWord → nj,outputTableauPosition → nm,gateListCircuit_input → nn,fourierArenaCosetCost → np,constantLeftEmbedding → nq,colorPrefixControlled → nr,stripIntegerWeightFactors → nt,fourierPreparedInputFrame → nv,fixedEnvironmentEmbedding → nw,dataOutputColumnEmbedding → nx,wordCosetCircuitCost → ny,upGridWidth → nA,stripPathStepUnitary → nB,shapeTableauEncoding → nC,rotationParameterRun → nD,inverseFourierRow → nE,inductionInputLambda → nF,implementationTrials → nG,fourierCandidateWire → nH,encodedWordEmbedding → nI,effectiveSecondInput → nJ,cosetWordPermutation → nK,compileReversibleProgram_unitary → nL,balancedQubitUnitary → nM,SpechtModel_trace → nN,youngFiniteTableau_shape → nO,wordCosetSwapPermutation → nP,tableauFormatPermutation → nQ,tableauFormatCircuitCost → nR,successorAssemblyUnitary → nS,stripStepGridPermutation → nT,schurOutputFormatUnitary → nU,predecessorTableauxEquiv → nV,liftWireEquiv_unselected → nW,inductionTagSumEmbedding → nX,gridInsert → nY,dataSpechtStageEmbedding → nZ,IsYoungCorner → n0,FourierMultiplicityIndex → n1,successorPreparationCircuitCost → n2,fourierArenaAlgorithmFactorCost → n3,compileReversibleProgram_length → n4,uniformSeedIsometry → n5,stripWordPathMatrix → n6,stripRemovedDiagram → n7,schurValidLabelFlag → n8,rejectionBitSamples → n9,reindexStarAlgEquiv → n_,inductionConjugator → oa,arrayWordLookupCost → ob,alphabetStripMatrix → oc,youngWordUnitary → od,youngRepresentationAt_adjacent → oe,youngFourierBranchEquiv → og,wordCosetRawPermutation → oh,stableLetterRank → oj,positiveDenominatorCost → om,inputDenominator → oo,inductionTagSwap → oq,inductionOutputIsometry → os,basisPermutation_conjTranspose → ou,adjointCircuit → ov,flattenedSuccessorPartialWord → oy,zeroExcept → oz,youngCoordinateUnitary → oA,wordSortedBitsCost → oB,wordSortPermutationBit → oC,tableauCellCoordinates → oD,stripUpperNodeWord → oE,stripChainTableau_snoc → oF,stripArenaWireSumEquiv → oG,partitionInclusion → oH,fourierQuantumStepCost → oI,diagram_colLen_le_card → oK,dataProcessorSelection → oL,cosetWordMap → oM,cosetRowWord → oN,completedNumeratorCost → oO,colorPrefixPartialWord → oP,colorPrefixPartialCost → oQ,cellPairSine → oR,booleanControlledGates → oS,booleanControlComputed → oT,SharedRegisterWire → oU,successorTransferPermutation → oW,successorAssemblyPermutation → oX,stripStepRowClearPermutation → oY,restrictCircuit → oZ,registerControlledUnitaryHom → o0,finiteComputedXorPermutation → o1,booleanDataWire → o2,andXorWireEquiv → o3,snocBitsEquiv → o5,schurSwap → o6,bitWidthEquiv → o8,WordCosetWire → o9,youngCorner_eq_rowEnd → o_,upEncodedTableauFrame → pa,stripPathArenaFactors → pb,schurOutputFormatWire → pd,inductionSourceLambda → pe,implementationSamples → pg,adjacentPairEmbedding → ph,wordCosetProductPermutation → pk,successorUpCircuitSizeBound → pl,successorDiagramPermutation → pn,stripWeightPathFiniteMatrix → po,stripStepRowCopyPermutation → pq,stripGridRowCount → pr,stripCleanupWidth → pv,rotationInputBits → pw,rejectionBitWords → px,reindexUnitaryHom → py,inductionTagWidth → pz,gateListAsUnitary → pA,dataProcessorWire → pB,youngBranchEmbedding → pC,upTableauFrame → pE,swapPairBit → pG,successorPreparationAtGrid → pH,stripStepColumnPermutation → pI,stripStepColumnInput → pJ,stripIntegerWeightWordCost → pK,stripFrameIndexEquiv → pL,shapeStripWord → pM,rotationHalfPreFloor → pN,physicalWordBits_row → pO,permutationArrayInverseBit → pP,mul_basisPermutation → pQ,involutionReflectionMatrix → pR,gridHook → pS,fourierPreparedOutputFrame → pT,foldl_gateMatrix_mul → pU,finiteEncodingSwitch → pV,dataSpechtWire → pW,dataSeedDecoderPermutation → pX,cosetWordBooleanCost → pY,colorPrefixPreparationCost → p0,boundedCosetGroupEmbedding → p3,appendStandardTableau_last → p4,youngSpechtModel → p5,injectionProgram → p7,circuitLinearMap → p8,circuitKraus → p9,unflatten_flattenHookGrid → p_,tableauPartner_of_canSwap → qa,stripEndpointRowArrayCost → qb,relabelSemistandard_cells → qc,flattenedStripPartialWord → qd,blockXorFinitePermutation → qe,unitaryExtensionHom → qf,tableauPartnerEquiv → qh,inductionGlobalInput_seed_orthogonal → qi,implementationPhysicalInputSelection → qj,gridHookProductWord → qk,fourierRowEmbedding → ql,fourierArrayWord_at → qm,fourierArenaAtWidth → qn,encodedWord_finProd → qo,complexPlaneUnitary → qr,candidateEncodeCost → qt,candidateDecodeCost → qu,xorTargetWord → qv,wordCosetSortPermutation → qw,tableauWordIn → qy,spechtDim_pos → qA,sharedUnitaryComposition → qB,shapeStripPhysicalBranch → qC,rejectionWord → qD,inductionSwapPermutation → qE,inductionRestBooleanCost → qF,givensUnitary → qG,cosetWorkWire → qH,dyadicBitWeight → qM,arrayWordLookup → qN,youngCorner_rowLen → qO,wordBitsAction_mul → qQ,stripStepCellInput → qR,stripPathArenaStep → qS,spechtDim_eq_card_standardTableaux → qT,rejectionWidth_pos → qU,injectionFirstWire → qW,complexPlaneMatrix → qX,cellPairDifference → qY,StripEndpointInput → qZ,reindex_one → q1,permutationArrayInverse → q2,fourWireB → q3,commonWeightPartialWord → q4,blockXorMap → q5,blockRecoverPermutation → q6,youngCharacter_eq_spechtCharacter → q7,involutionReflectionMatrix_mulVec → q8,intertwinerMultiplicity_character → q9,uniformBitsColumn → rb,tableauContentDifference_ne_zero → rg,suffixEnvironmentEquiv → rh,stripPartialWeightWord → rj,stripFrameReorder → rl,stripColumnPreparation → rm,stripColumnCircuitCost → rn,rotationAngleBits → ro,reindexWireSource → rp,krausLinearMap → rt,inductionSwapFunction_involutive → ru,inductionInputTag → rv,dataRawOutputWire → ry,countBits_eq_card → rz,castCellPair → rC,boolean_good_cons_tail → rD,booleanControl_wire_ne → rE,blockXorTarget → rF,TableauFormatWire → rG,standardTableau_has_predecessor → rH,isotypic_product_identity_entry → rI,appendStandardTableau_prefix_at → rJ,youngEdgeCorner_erase → rK,weightIndex_bit_bound → rL,tensorPermutation_rep → rM,prefixUnselectedEquiv → rO,disjointPairEmbedding → rP,stripGridRowWord → rQ,packFour_D → rS,packFour_C → rT,packFour_A → rU,inductionSeedTag → rV,inductionOldWire → rW,fullTableauSplit → rX,fourierWorkWidth → rY,encodedSigmaPair → rZ,cosetActionInput → r2,ListsGrid → r3,stripGridNode → r4,sortedLetters → r5,gateAsUnitary → r7,wordStableRankOneHot → r9,wideDenominatorWords → r_,tableauPrefixGridBit → se,tableauPartner_of_not_canSwap → si,schurOutputGTUnitary → sj,schurOutputCosetPack_selected → sm,registerControlledUnitary_one → sn,registerControlledUnitary_mul → ss,gridAddable → su,dataShapeProgramCost → sv,coordinateWordEncode → sw,cellPairMix → sy,appendStandardTableau_partner → sA,CellPair → sB,tableau_adjacent_row_content → sC,successorUpSeed → sE,stripStepExpand → sF,stableLetterKey → sG,schurOutputCosetSelection_at → sH,inputWeightMask → sI,inductionGlobalPairEmbedding → sJ,gridHookFactors → sK,appendStandardTableau_prefix → sL,appendStandardTableau_cosine → sM,unflattenStripGrids → sN,tableauFormatOutput → sO,swapStandardTableau → sP,productSeedBitIndex → sQ,gridHookProductCost → sR,dataTableauFunction → sS,booleanOutputSource → sT,StripCleanupRawWire → sU,youngBranchEmbedding_single → sV,xorFirstWord → sW,gridHookWord → sY,fourWireA → sZ,GridLower → s0,wordStableRankCost → s3,tableauFormatInput → s5,successorPartialWeightWord → s6,stripLowerNodeWord → s7,stripEndpointRowLengthCost → s8,stabilizerPrepSumEmbedding → s9,stabilizerFourierSelection → s_,inductionGlobalOutputFrame → tb,fourIndexEquiv → tc,dataOutputWire → td,cosetGroupWire → te,candidateTransferSizeBound → tf,appendStandardTableau_sine → tg,wordSortedEncoding_action → th,tableauPartner_involutive → ti,parameterZeroRotationCost → tj,outputEnvironmentAssemble → tk,fourierArenaInductionCost → tl,flattenedSuccessorWeights → tn,wordCosetSwapBits → tp,traceSeedRegister → tq,tableauShape_card → ts,stripGridNodeWord → tv,sortedBoundedWord → tw,dataValidFunction → tA,dataShapeFunction → tB,dataHighEmbedding → tC,cosetProductInput → tD,FourierArenaIndex → tF,youngEdgeCorner_isCorner → tG,wordBitsAction_fixed_iff → tI,stripRowTableauEmbedding → tK,shapeCastStandardTableau → tM,inductionTagSwap_control → tN,inductionGlobalBealsStep → tO,fourTransferSumEmbedding → tP,boundedWordBitsInclusion → tQ,blockXorInput → tR,blockTargetBits_selected → tS,stripStepRowClearSource → tT,sharedRegisterBitsEquiv → tU,rotationSinFloor → tV,rotationCosFloor → tW,reindexWireSource_clean → tX,prefixArraySumEmbedding → tY,gridHookWordCost → t3,gridAddable_diagram_iff → t4,fourWireD → t5,fourWireC → t6,dataTableauInput → t7,dataSeedDecoderFunction → t8,cosetWordMap_involutive → t9,cosetDivideInput → t_,computedBitAngle → ua,commonWeightPartialCost → ub,commonWeightBooleanCost → uc,colorWord_action → ud,booleanOracleState_data → ue,AlphabetStripSchurIndex → uf,swapWireProgram_action → ug,stripStepRowCopySource → ui,prefixPermutation_last → uk,inductionTagSwap_label → uo,finiteRepDecomposition → uq,circuitUnitary_unitary → uu,cellPairWord → uv,StripWeightFactorIndex → uw,injectionOutput → ux,cosetSortedWire → uy,youngEdge_erase_cells → uA,wordCosetFourierFrame → uB,tableauDifferenceWord → uC,stripEndpointRowArray → uD,stableLetterRankEquiv → uE,oneHotOracleSizeBound → uF,involution_equiv_symm → uG,inductionTagSwap_last → uH,flattenedStripWeights → uI,dataSeedDecoderTarget → uJ,appendStripRowTableau → uK,adjacent_positions_ne → uL,youngCharacter → uM,wordEarlier → uN,wordCosetFourierPack → uO,upYoungWireSelection → uQ,uniformMean → uR,tableau_box_le_index → uS,successorWeightWidth → uT,stripSlotWidth → uU,qubits_two_mul → uV,lastTransversal_last → uZ,insertYoungBox → u0,inductionTagSwap_old → u1,fourierOutputAtWidth → u2,dataChoiceWire → u3,cosetCanonicalTarget → u4,canonicalSpechtModel → u6,adjointGate → u7,StripWordPaths → u8,StripChainPeel → u9,youngMatrixAt_entry → u_,xorFirstPermutation → va,splitSelected_apply → vb,nestedRotationAngle → vc,liftWireMatrix_gate → vd,fourMidSumEmbedding → ve,exists_swapLastWord → vf,dataFlagEnvironment → vg,compileReversibleOp → vh,wordCosetSort → vj,oneRowDiagram → vk,wordIsZero → vn,rowStandardTableau → vo,packFour_B → vq,liftWireMatrix_one → vr,intertwinerVectors → vs,finiteWordEncoding → vt,dataHighWordTarget → vu,cosetCanonicalWire → vv,blockRecoverTarget → vw,youngLocalUnitary → vx,vectorMatrixEquiv → vz,switchedWord → vA,successorUpBranch → vB,shapePathEncoding → vC,schurOutputGTWire → vD,rejectionTrialBit → vE,gridHookCountCost → vF,foldl_mapGate_one → vG,edgeAdjacent → vH,dataTableauTarget → vI,cosetRawWire → vJ,blockRecoverInput → vL,TableauSchurIndex → vM,twoGateSelection → vN,sigmaSwap → vO,oneGateSelection → vP,injectionCircuit → vQ,cosetGroupTarget → vS,StripWeightPaths → vU,StripCleanupWire → vV,FourierGridIndex → vW,swapWireProgram → vX,stripLowerNodes → vY,dataValidTarget → vZ,dataShapeTarget → v3,cosetTempTarget → v5,cosetSortTarget → v7,binaryWordEquiv → v8,spechtDim_zero → wb,dataValidInput → wc,cosetRawTarget → wd,wordSortedBit → we,dataValidWire → wh,gridNorth → wk,sigma_coord → wm,oneRowShape → wq,gridWest → wt,mapGate → wx,firstBits → wA,lastBits → wB
open RandomDimReduction.Channel.BooleanPrograms renaming binaryValue → af,HasProgram → aj,constantWord → au,HasPredicateProgram → aA,constantWord_value → bL,arithmeticNatRun → bS,binaryValue_lt → cX,registerValues → dC,binaryValue_natBits → dL,bool_false → dY,predicateBit_true → eC,wordOperationCost → eZ,predicateBit → fc,bool_true → f2,countBits → g8,ThresholdFrame → g9,bitValue → jD,binaryValue_injective → jV,pairWordInput → jY,multiplyRegisterProgram → kq,multiplyRegisterInstruction → kz,bitsEqual_correct → kR,binaryLess → kS,binaryValue_testBit → k1,productBitProgram → mb,denominatorWord → mq,addRegisterInstruction → mN,absoluteDifferenceWord → mO,divisionWordCost → mY,bitsEqual → mZ,thresholdCandidate → m1,addRegisterProgram → nf,padWord → nk,subsetWordMask → oi,divisionOracleCost → oJ,sumBitProgram → o4,unaryCount → pF,complementWord → pZ,thresholdWord → qx,subtractCarry → qz,productWordCost → qL,lookupWord → qV,thresholdCandidateFrame → q0,thresholdStage → rf,subtractWord → ri,partialProduct → rq,multiplyWord → rr,divisionPredicate → rx,productInputBits → rR,divideWord → r0,numeratorWord → r6,addWord → r8,minWord → sX,thresholdJoint → s4,sqrtOracleCost → ta,subsetWordSumCost → tu,productWord → tx,maxWord → tz,arithmeticWordRun → tE,successorLess → tJ,sqrtPredicate → tL,sumInputBits → uh,sqrtWordCost → uj,opValue → um,decodeOneHot → ur,ArithmeticValid → uz,carryOut → u5,bool_prod_eq_true → vK,sqrtWord → wa,subsetWordSum → wg,sumWord → wv,swapWords → wy,fullCarry → wz,Good → wC,fullSum → wD
open RandomDimReduction.Channel.HookContent renaming WordFrame → bG,tableauSortInput → cm,offsetFilling → cH,frameFilling → cI,diagramStableCellIndex → cJ,SlotFrameInput → c9,natNeighbor → du,EntryBounds → eS,frameGrid → eU,FrameEncodesFilling → gq,wordMoveCost → iK,sortedTableauWord → iM,frameWord → jw,sortCellValue → kJ,WeylComparisonInput → k2,StaticContentSlots → lG,wordPointStep → lH,tableauOutputWord → l_,slotOffset → mj,maskedRankOneHot → mW,padTableauPosition → m7,frameOfContent → na,contentFromSlots → ot,FrameEncodesJT → ow,tableauStep → ox,tableauGridCode → oV,maskedEarlier → o7,sortedTableauWordCost → pc,wordTableauOutput → pj,wordTableauAlgorithm → pD,tableauAlgorithm → p6,tableauWeylDataCost → qg,wordTableauCost → qI,wordTableauCell → qJ,wordRightChoice → qK,wordJTStep → qP,wordMove → q_,weylBasePredicate → ra,slotTableauGridOutput → rN,tableauWeylData → sD,wordResetHole → tH,natJTStep → tZ,wordCanStop → uP,offsetState → uW,maskedRankIndicators → uX,maskedRankCost → uY,wordPointCost → vi,incrementWord → vl,decrementWord → vm,wordCellCost → vy,frameHole → vR,wordOutputCost → v9,wordJTCost → v_,slotFrame → wj,slotsInput → wu
open RandomDimReduction.Channel.GaplessSemistandard renaming tableau → e3
open Fintype renaming card → Zaa,equivFin → Zaf,card_fin → Zan,card_prod → ZaL,sum_prod_type → Zbx,card_sum → Zck,sum_sigma → Zcz,card_congr → ZcF,card_fun → Zdp,card_coe → ZdI,card_ne_zero → ZdK,sum_bool → ZdX,card_perm → Zea,card_sigma → Zef,card_bool → ZeH,sum_unique → Zfy,card_le_of_injective → ZfG
open Matrix renaming unitaryGroup → Zab,mul_assoc → Zad,reindex → Zai,kronecker → Zam,mulVec_mulVec → Zap,mul_apply → Zav,one_mul → ZaF,conjTranspose_apply → ZaH,conjTranspose_mul → ZaN,mul_one → ZaO,submatrix_apply → ZaY,single → ZaZ,mulVec_smul → Zba,one_apply → Zbc,blockDiagonal' → Zbq,mulVec_sum → Zbs,mulVec → ZbH,sum_apply → ZbJ,conjTranspose_reindex → ZbK,kroneckerMap_apply → ZbL,one_mulVec → ZbW,reindex_apply → ZbZ,conjTranspose_conjTranspose → Zce,smul_apply → Zcf,star_eq_conjTranspose → Zcv,blockDiagonal'_apply_eq → ZcK,trace_mul_cycle → Zdg,conjTranspose_one → Zdj,mul_kronecker_mul → Zds,blockDiagonal'_apply_ne → Zdt,trace → ZdA,mul_sum → ZdB,mul_smul → ZdC,blockDiagonal → ZdE,vecMulVec → ZdP,of_apply → ZdR,single_apply → ZdS,blockDiagonal'_apply → Zej,map_apply → Zem,conjTranspose_kronecker → Zen,one_apply_eq → Zev,smul_mul → ZeC,zero_apply → ZeE,mulVec_add → ZeK,sum_mul → ZeL,blockDiagonal'_mul → ZeP,star_mulVec → ZeT,dotProduct_mulVec → ZeU,diagonal → ZeX,vecMulVec_apply → ZeY,trace_smul → Zfa,add_mul → Zfe,sub_mul → Zff,trace_sum → Zfk,one_kronecker_one → ZfF,toEuclideanLin_apply → ZfO,isHermitian_conjTranspose_mul_self → Zgk,blockDiagonal'_conjTranspose → Zgn
open Real renaming sqrt → Zac,arctan → ZaW,log → Zbm,sqrt_nonneg → ZbE,sq_sqrt → ZbS,sin → Zcq,norm_eq_abs → ZcD,cos → ZcV,mul_self_sqrt → ZeS,sqrt_zero → ZeZ
open Equiv renaming Perm → Zae,symm_apply_apply → Zah,refl → ZaB,coe_fn_mk → ZaQ,trans_apply → Zbi,apply_symm_apply → Zbu,swap → Zbv,toEmbedding_apply → ZbB,prodCongr → Zcm,ext → ZcU,swap_apply_of_ne_of_ne → ZcY,swap_apply_left → ZdG,refl_apply → ZdU,swap_apply_right → Zec,symm_symm → Zfm,refl_symm → ZfH
open Function renaming update → Zag,update_of_ne → Zax,update_self → ZaK,comp_apply → Zbe,comp_def → ZbR,Injective → Zcd,Surjective → Zdc,Involutive → Zfs,iterate_succ_apply' → Zfv,update_eq_self → ZfT
open Finset renaming sum_congr → Zaj,mem_univ → Zat,mul_sum → ZaM,sum_const_zero → Zbh,sum_eq_single → Zbw,card_le_card → Zby,univ → ZbI,sum_le_sum → ZbV,sum_comm → ZbX,card_univ → ZbY,sum_ite_eq' → Zcg,sum_const → Zci,sum_apply → Zcn,sum_mul → Zct,smul_sum → ZcJ,sum_eq_zero → ZcW,mem_erase → Zdo,card_fin → Zdq,sum_ite_eq → ZdD,mem_filter → ZdF,prod_pos → ZdT,sum_div → Zeb,mul_prod_erase → Zee,card_empty → Zeh,sum_insert → Zey,mem_insert_of_mem → ZeB,sum_subtype → ZeG,prod_congr → ZeJ,single_le_sum → ZeW,induction_on → Zfb,subset_univ → Zfi,card_bij → Zfj,sum_filter → Zfo,sum_subset → Zfp,mem_singleton → Zfq,sum_sub_distrib → Zfr,sum_neg_distrib → ZfM,prod_le_prod → ZfW,eq_of_subset_of_card_le → Zga
open Fin renaming ext → Zak,last → Zal,addCases → Zao,castLE → Zaz,cast → ZaI,addCases_left → ZaS,addCases_right → ZaT,val → ZaV,cases → ZbQ,snoc → Zcy,natAdd_eq_addNat → ZcA,val_castLE → Zdb,val_natAdd → Zdr,elim0 → Zdw,val_last → Zdx,val_cast → ZdL,val_castAdd → Zei,snoc_last → Zeo,snoc_castSucc → Zep,val_castSucc → Zeq,cases_succ → Zeu,cast_refl → ZeO,cases_zero → ZeR,sum_univ_castSucc → ZfN,castSucc_ne_last → ZfX
open Sum renaming inl → Zaq,inr → Zar,elim_inr → ZaP,elim → Zbd,elim_inl → Zbt
open Function.Embedding renaming coeFn_mk → Zas,trans_apply → Zbz,ext → ZbT,prodMap → ZeN,subtype → Zgi
open QAlgorithms renaming traceNorm → Zau,idTensorSuperop → ZdQ
open OAI.Saxl renaming HorizontalStrip → Zaw
open Nat renaming testBit → Zay,zero_le → ZaE,le_of_lt → ZaJ,mod_eq_of_lt → Zbj,succ_le_of_lt → Zbk,mul_comm → Zbn,pow_le_pow_right → Zbo,zero_add → ZbC,mul_le_mul_left → ZbD,add_zero → ZbG,cast_nonneg → ZbU,le_succ → Zch,pow_lt_pow_right → Zcr,add_le_add_left → Zcu,cast_add → Zcw,cast_one → Zcx,mul_le_mul_right → ZcB,sub_le → ZcC,ne_of_gt → ZcG,add_comm → ZcM,div_le_self → ZcN,cast_sub → ZcO,clog → ZcS,lt_succ_self → Zda,add_assoc → Zdd,mul_le_mul → Zdf,lt_two_pow_self → Zdk,cast_mul → Zdn,add_le_add → Zdv,mod_lt → Zdy,mul_zero → Zdz,cast_pow → ZdH,le_add_right → ZdM,le_of_not_gt → ZdN,ne_zero_of_lt → ZdO,pow_le_pow_left → ZdY,factorial_ne_zero → ZdZ,cast_ofNat → Zed,add_le_add_right → Zek,min_le_left → Zel,testBit_eq_false_of_lt → Zer,mod_add_div → Zes,le_pow_clog → ZeM,one_lt_two_pow → ZeQ,factorial_succ → Zfn,strong_induction_on → Zfu,not_lt_zero → ZfC,lt_succ_of_le → ZfD,min_le_right → ZfE,testBit_mul_two_pow → ZfL,clog_le_of_le_pow → ZfY,clog_mono_right → Zge,mul_self_le_mul_self → Zgg
open Prod renaming ext → ZaA,fst → ZaU,snd → Zbb
open Subtype renaming ext → ZaC
open List renaming length_cons → ZaD,length_nil → Zbp,ofFn → ZbF,prod_nil → ZbN,length_append → ZbP,mem_cons → Zca,prod_cons → Zcc,not_mem_nil → Zcj,map_cons → ZcE,foldl_cons → ZcL,length_map → ZcQ,foldl_append → Zde,prod_append → Zdm,length_ofFn → ZdW,map_ofFn → Zet,foldl_nil → Zez,finRange → ZeA,prod_singleton → ZeF,getD_eq_default → Zfd,length_reverse → Zfh,ofFn_zero → Zfz,ofFn_succ' → ZfA,concat_eq_append → ZfB,length_singleton → ZfJ,get_eq_getElem → ZfK,mem_cons_of_mem → ZfS,length_finRange → Zgd
open Bool renaming xor → ZaG,false_eq_true → Zbf,false_xor → ZbO,xor_false → ZdV
open QAlgorithms.Schur renaming spechtCharacter → ZaR,tensorPermutation → Zcp,isotypicProjector → ZcT,Partition → Zfx
open ENNReal renaming ofReal → ZaX,ofReal_le_ofReal → ZcP
open Ne renaming symm → Zbg
open WildeQIT.EntBreaking renaming IsQuantumChannel → Zbl
open WildeQIT renaming partialTraceRight → Zbr
open Submonoid renaming coe_mul → ZbA,coe_one → Zdl
open Prod.mk renaming injEq → ZbM
open False renaming elim → Zcb
open QAlgorithms.Papers.Independent.Renew46.P26 renaming prefixEmbedding → Zcl
open Pi renaming smul_apply → Zco
open Complex renaming star_def → Zcs,ofReal_mul → ZcZ,conj_ofReal → Zdi,ofReal_one → Zeg,norm_real → Zew,ofReal_zero → ZeI,re_sum → ZeV,normSq_nonneg → Zfg,ofReal_sub → Zfl,normSq_eq_conj_mul_self → ZfQ
open YoungDiagram renaming ext → ZcH,cells_bot → ZdJ,mem_iff_lt_rowLen → Zft
open Sigma renaming fst → ZcI
open Subsingleton renaming elim → ZcR
open Unitary renaming coe_star → ZcX,star_eq_inv → Zgb
open EuclideanSpace renaming single → Zdh,single_apply → ZfP,inner_eq_star_dotProduct → Zgj
open Classical renaming decEq → Zdu,propDecidable → ZfI
open QAlgorithms.Entanglement renaming IsCompletelyPositive → Zex
open KWSpectrum.Estimator renaming eq_2_4_projections → ZeD
open QAlgorithms.Papers.Independent.Next46.P26 renaming hookProduct → Zfc,hook → ZfU
open Equiv.Perm renaming mul_apply → Zfw,viaEmbeddingHom → ZfV,viaEmbedding_apply → Zgf,viaEmbedding_apply_of_notMem → Zgo
open LinearMap renaming sum_apply → ZfR
open Polynomial renaming eval_sub → ZfZ,natDegree_finsetProd_X_sub_C_eq_card → Zgl,prod_X_sub_C_coeff_card_pred → Zgm
open Int renaming toNat_of_nonneg → Zgc
open OneMemClass renaming coe_one → Zgh
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq
section
set_option maxHeartbeats 1000000
open BooleanPrograms
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
lemma K_ {a b:Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (e:a ≃ b) (U:Zab a ℂ):
    (py e U:Op b)=Zai e e (U:Op a):=rfl
end
section
open Matrix
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise
end
section
set_option maxHeartbeats 400000
open Matrix
open scoped Matrix ComplexConjugate
end
section
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
lemma Uz {n m:ℕ} (hm:n ≤ m) (p:sB n):
    qY (rC m hm p)=qY p:=rfl
end
section
lemma I5 (N m:ℕ) (hq:N < 2^qubits m):
    cT N m hq 0 (ZaE N)=1:=rfl
end
section
open Matrix
open scoped ComplexConjugate
open BooleanPrograms GTAlternating.Bases
end
section
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
lemma IX {L:Type} (d:L → ℕ) (A B:L → Type) (E:(l:L) → A l ≃ B l)
    (l:L) (i:Fin (d l)) (b:B l):
    (kA d A B E).symm ⟨l,(i,b)⟩=⟨l,(i,(E l).symm b)⟩:=rfl
end
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false
set_option linter.defProp false
section
open QAlgorithms Classical
open scoped BigOperators
namespace BooleanPrograms
end BooleanPrograms
end
attribute [-simp] RandomDimReduction.Channel.BooleanPrograms.bool_false RandomDimReduction.Channel.BooleanPrograms.bool_true
section
open QAlgorithms
namespace BooleanPrograms
attribute [-simp] bool_false bool_true
lemma xb {q:ℕ} (x y:Fin q → Bool):
    kS x y=true ↔ af x < af y:=by
  induction q with
  | zero=> simp [kS,af]
  | succ q ih=>
    have hx:=cX (fun i=> x i.castSucc)
    have hy:=cX (fun i=> y i.castSucc)
    have hh:=ih (fun i=> x i.castSucc) (fun i=> y i.castSucc)
    change (((!x (Zal q)) && y (Zal q)) ||
      ((!(ZaG (x (Zal q)) (y (Zal q)))) &&
        kS (fun i=> x i.castSucc) (fun i=> y i.castSucc)))=true ↔
      (if x (Zal q) then 2^q else 0)+af (fun i=> x i.castSucc) <
        (if y (Zal q) then 2^q else 0)+af (fun i=> y i.castSucc)
    cases ha:x (Zal q) <;> cases hb:y (Zal q) <;>
      simp [ha,hb,hh] <;> omega
end BooleanPrograms
end
section
open QAlgorithms
namespace BooleanPrograms
attribute [-simp] bool_false bool_true
lemma YM (a b c:Bool):
    jD (wD a b c)+2*jD (wz a b c)=jD a+jD b+jD c:=by
  cases a <;> cases b <;> cases c <;> decide
lemma PN {q:ℕ} (a b:Fin q → Bool) (c:Bool):
    af (r8 a b c)+2^q*jD (u5 a b c)=
      af a+af b+jD c:=by
  induction q with
  | zero=> simp [af,u5]
  | succ q ih=>
    have hlo:=ih (fun j=> a j.castSucc) (fun j=> b j.castSucc)
    have hhi:=YM (a (Zal q)) (b (Zal q))
      (u5 (fun j=> a j.castSucc) (fun j=> b j.castSucc) c)
    have hb (z:Bool):(if z then 2^q else 0)=2^q*jD z:=by cases z <;> simp [jD]
    simp only [af,r8,Zeo,Zep,u5,hb,pow_succ]
    have hw:=congrArg (fun z:ℕ=> 2^q*z) hhi
    nlinarith only [hlo,hw]
lemma FZ {q:ℕ} (a b:Fin q → Bool) (c:Bool):
    af (r8 a b c)=(af a+af b+jD c) % 2^q:=by
  calc
    _=(af (r8 a b c)+2^q*jD (u5 a b c)) % 2^q:=by
      simp [Nat.add_mod,Zbj (cX (r8 a b c))]
    _=_:=congrArg (fun z:ℕ=> z % 2^q) (PN a b c)
end BooleanPrograms
end
section
open QAlgorithms
namespace BooleanPrograms
attribute [-simp] bool_false bool_true
lemma xu (q:ℕ):af (fun _:Fin q=> false)=0:=by
  induction q with
  | zero=> rfl
  | succ q ih=> simp only [af,Zbf,if_false,zero_add,ih]
lemma WJ {q:ℕ} (r:ℕ) (a:Fin q → Bool) (b:Bool) (k:ℕ):
    af (rq r a b k)=(if b then af a*2^k else 0) % 2^r:=by
  cases b
  · change af (fun _:Fin r=> false)=0
    exact xu r
  · change af (fun j:Fin r=> Zay (af a*2^k) j.val)=_
    have hb:(fun j:Fin r=> Zay ((af a*2^k) % 2^r) j.val)=
        (fun j:Fin r=> Zay (af a*2^k) j.val):=by
      funext j
      simp [Nat.testBit_mod_two_pow,j.isLt]
    rw [← hb,dL (Zdy _ (by positivity))]
    simp
lemma QX {p q:ℕ} (r:ℕ) (a:Fin q → Bool) (b:Fin p → Bool):
    af (rr r a b)=(af a*af b) % 2^r:=by
  induction p with
  | zero=> simp only [rr,af,xu,Zdz,Nat.zero_mod]
  | succ p ih=>
    simp only [rr,FZ,ih,WJ,jD,Zbf,
      if_false,ZbG,af]
    cases hb:b (Zal p) <;>
      simp [hb,Nat.mul_add,Nat.add_mod,ZcM]
end BooleanPrograms
end
section
open QAlgorithms
namespace BooleanPrograms
attribute [-simp] bool_false bool_true
lemma Bc (r N:ℕ):
    af (fun j:Fin r=> Zay N j.val)=N % 2^r:=by
  have hb:(fun j:Fin r=> Zay (N % 2^r) j.val)=
      (fun j:Fin r=> Zay N j.val):=by
    funext j
    simp [Nat.testBit_mod_two_pow,j.isLt]
  rw [← hb,dL (Zdy _ (by positivity))]
lemma padWord_value {q:ℕ} (r:ℕ) (hr:q ≤ r) (a:Fin q → Bool):
    af (nk r a)=af a:=by
  change af (fun j:Fin r=> Zay (af a) j.val)=_
  rw [Bc,Zbj]
  exact (cX a).trans_le (Zbo (by decide) hr)
lemma QY {p q r:ℕ} (hr:q+p ≤ r) (a:Fin q → Bool) (b:Fin p → Bool):
    af (rr r a b)=af a*af b:=by
  rw [QX,Zbj]
  by_cases ha0:af a=0
  · simp only [ha0,Nat.zero_mul]
    positivity
  · have hp:=Nat.mul_lt_mul_of_pos_left (cX b) (Nat.pos_of_ne_zero ha0)
    have hq:=ZcB (2^p) (ZaJ (cX a))
    have h:=hp.trans_le hq
    rw [← pow_add] at h
    exact h.trans_le (Zbo (by decide) hr)
lemma Jz {q:ℕ} (a b:Fin q → Bool):
    (!binaryLess a b)=true ↔ af b ≤ af a:=by
  rw [Bool.not_eq_true',Bool.eq_false_iff,ne_eq,xb,not_lt]
end BooleanPrograms
end
section
open QAlgorithms
namespace BooleanPrograms
attribute [-simp] bool_false bool_true
lemma SA {q:ℕ} (b:ℕ) (hb:b < q) (x:Fin q → Bool)
    (hx:af x+2^b < 2^q):
    af (m1 b x)=af x+2^b:=by
  have hp:2^b < 2^q:=Zcr (by decide) hb
  rw [m1,FZ,dL hp]
  simp only [jD,Zbf,if_false,ZbG,Zbj hx]
lemma VH {q:ℕ} (b:ℕ) (hb:b ≤ q) (P:(Fin q → Bool) → Bool)
    (x:Fin q → Bool) (target:ℕ)
    (hP:∀ y,P y=true ↔ af y ≤ target)
    (hlo:af x ≤ target) (hhi:target < af x+2^b)
    (hfit:af x+2^b ≤ 2^q):af (qx b P x)=target:=by
  induction b generalizing x with
  | zero=> simp only [qx];simp only [pow_zero] at hhi;omega
  | succ b ih=>
    have hpow:0 < 2^b:=by positivity
    have hc:af (m1 b x)=af x+2^b:=by
      apply SA b (by omega)
      rw [pow_succ] at hfit
      omega
    rw [qx]
    by_cases hm:P (m1 b x)=true
    · rw [if_pos hm]
      apply ih (by omega) _ ((hP _).mp hm)
      · rw [hc,pow_succ] at *
        omega
      · rw [hc,pow_succ] at *
        omega
    · rw [if_neg hm]
      apply ih (by omega) x hlo
      · have hn:¬af (m1 b x) ≤ target:=fun h=> hm ((hP _).mpr h)
        rw [hc] at hn
        omega
      · rw [pow_succ] at hfit
        omega
lemma Du {q:ℕ} (P:(Fin q → Bool) → Bool) (target:ℕ)
    (hP:∀ y,P y=true ↔ af y ≤ target) (ht:target < 2^q):
    af (qx q P (fun _=> false))=target:=by
  apply VH q le_rfl P _ target hP
  · rw [xu]
    omega
  · simpa only [xu,ZbC] using ht
  · simp only [xu,ZbC,le_refl]
end BooleanPrograms
end
section
open QAlgorithms
namespace BooleanPrograms
attribute [-simp] bool_false bool_true
lemma OE {ι:Type} {q:ℕ} (b:ℕ)
    (P:(g9 ι q → Bool) → Bool) (z:g9 ι q → Bool):
    (fun j=> s4 b P z (Zar j))=
      qx b (fun v=> P (Zbd (fun i=> z (Zaq i)) v))
        (fun j=> z (Zar j)):=by
  induction b generalizing z with
  | zero=> rfl
  | succ b ih=>
    rw [s4,ih,qx]
    have aaa:(fun i=> rf b P z (Zaq i))=(fun i=> z (Zaq i)):=rfl
    rw [aaa]
    have ab0:(fun j=> rf b P z (Zar j))=
        if P (q0 b z) then m1 b (fun j=> z (Zar j))
        else (fun j=> z (Zar j)):=by
      funext j
      by_cases h:P (q0 b z)=true
      · simp only [rf,ZaP,if_pos h]
      · simp only [rf,ZaP,if_neg h]
    rw [ab0]
    rfl
end BooleanPrograms
end
section
open QAlgorithms
namespace BooleanPrograms
attribute [-simp] bool_false bool_true
lemma R3 {q:ℕ} (x:Fin (2*q) → Bool) (v:Fin q → Bool)
    (hD:0 < af (mq x)):
    rx (Zbd x v)=true ↔
      af v ≤ af (r6 x)/af (mq x):=by
  unfold rx
  rw [Jz,padWord_value (2*q) (by omega),QY (by omega:q+q ≤ 2*q)]
  exact (Nat.le_div_iff_mul_le hD).symm
lemma Q7 {q:ℕ} (x:Fin (2*q) → Bool)
    (hD:0 < af (mq x)):
    af (r0 x)=af (r6 x)/af (mq x):=by
  unfold r0
  rw [OE]
  apply Du
  · intro v
    exact R3 x v hD
  · exact (ZcN _ _).trans_lt (cX (r6 x))
end BooleanPrograms
end
section
open QAlgorithms
namespace BooleanPrograms
attribute [-simp] bool_false bool_true
lemma VV {q:ℕ} (x:Fin (2*q) → Bool) (v:Fin q → Bool):
    tL (Zbd x v)=true ↔ af v ≤ Nat.sqrt (af x):=by
  unfold tL
  rw [Jz,QY (by omega:q+q ≤ 2*q)]
  exact Nat.le_sqrt.symm
lemma YX {q:ℕ} (x:Fin (2*q) → Bool):
    af (wa x)=Nat.sqrt (af x):=by
  unfold wa
  rw [OE]
  apply Du
  · intro v
    exact VV x v
  · apply Nat.sqrt_lt'.mpr
    have h:=cX x
    simpa only [Zbn 2,pow_mul] using h
end BooleanPrograms
end
section
open QAlgorithms
namespace BooleanPrograms
attribute [-simp] bool_false bool_true
lemma DR {q:ℕ} (b:Fin q → Bool):
    af (pZ b)+af b+1=2^q:=by
  induction q with
  | zero=> rfl
  | succ q ih=>
    have h:=ih (fun i=> b i.castSucc)
    change af (fun i=> !(b i.castSucc))+af (fun i=> b i.castSucc)+1=2^q at h
    by_cases hb:b (Zal q)=true
    · simp [af,pZ,pow_succ,hb]
      omega
    · have hf:b (Zal q)=false:=by cases hv:b (Zal q) <;> simp_all
      simp [af,pZ,pow_succ,hf]
      omega
lemma KT {q:ℕ} (a b:Fin q → Bool):
    qz a b=true ↔ af b ≤ af a:=by
  have h:=PN a (pZ b) true
  have hc:=DR b
  have hlo:=cX (ri a b)
  change af (ri a b)+2^q*jD (qz a b)=_ at h
  simp only [jD,if_true] at h
  cases hs:qz a b
  · simp only [hs,Zbf,if_false,Zdz,ZbG] at h
    simp only [Zbf,false_iff]
    omega
  · simp only [hs,if_true,Nat.mul_one] at h
    constructor
    · intro _;omega
    · intro _;rfl
lemma DY {q:ℕ} (a b:Fin q → Bool):
    af (ri a b)=
      if af b ≤ af a then af a-af b
      else af a+2^q-af b:=by
  have h:=PN a (pZ b) true
  have hc:=DR b
  change af (ri a b)+2^q*jD (qz a b)=_ at h
  simp only [jD,if_true] at h
  by_cases hba:af b ≤ af a
  · have hs:=(KT a b).mpr hba
    rw [if_pos hba]
    simp [jD,hs] at h
    omega
  · have hs:qz a b=false:=by
      cases hs:qz a b
      · rfl
      · exact Zcb (hba ((KT a b).mp hs))
    rw [if_neg hba]
    simp [jD,hs] at h
    omega
end BooleanPrograms
end
section
open QAlgorithms
namespace BooleanPrograms
attribute [-simp] bool_false bool_true
lemma QW {q:ℕ} (a b:Fin q → Bool):r6 (jY a b)=a:=by
  funext j
  simp only [r6,jY,dif_pos j.isLt]
lemma Aa {q:ℕ} (a b:Fin q → Bool):mq (jY a b)=b:=by
  funext j
  have hn:¬q+j.val < q:=by omega
  simp only [mq,jY,dif_neg hn,Nat.add_sub_cancel_left]
lemma NU {q:ℕ} (a b:Fin q → Bool):
    af (sX a b)=min (af a) (af b):=by
  by_cases h:kS a b=true
  · have hw:sX a b=a:=by funext j;exact if_pos h
    rw [hw,min_eq_left ((xb a b).mp h).le]
  · have hw:sX a b=b:=by funext j;exact if_neg h
    have hba:af b ≤ af a:=by
      have hn:¬af a < af b:=fun hh=> h ((xb a b).mpr hh)
      omega
    rw [hw,min_eq_right hba]
lemma WordOp.xj {q:ℕ} (op:WordOp) (a b:Fin q → Bool)
    (hv:op.valid (af a) (af b)):
    af (op.wordValue a b)=op.natValue (af a) (af b) % 2^q:=by
  cases op with
  | constant n=> exact Bc q n
  | add=> simpa only [WordOp.wordValue,WordOp.natValue,jD,Zbf,if_false,ZbG] using FZ a b false
  | multiply=> exact QX q a b
  | subtract=>
    change af b ≤ af a at hv
    change af (ri a b)=(af a-af b) % 2^q
    rw [DY,if_pos hv,Zbj ((ZcC _ _).trans_lt (cX a))]
  | divide=>
    have hd:0 < af (mq (jY a b)):=by rw [Aa];exact hv
    change af (r0 (jY a b))=(af a/af b) % 2^q
    rw [Q7 _ hd,QW,Aa,
      Zbj ((ZcN _ _).trans_lt (cX a))]
  | squareRoot=>
    change af (wa (nk (2*q) a))=Nat.sqrt (af a) % 2^q
    rw [YX,padWord_value (2*q) (by omega),
      Zbj ((Nat.sqrt_le_self _).trans_lt (cX a))]
  | minimum=>
    change af (sX a b)=min (af a) (af b) % 2^q
    rw [NU,Zbj ((min_le_left _ _).trans_lt (cX a))]
end BooleanPrograms
end
section
open QAlgorithms
namespace BooleanPrograms
attribute [-simp] bool_false bool_true
lemma ArithmeticInstruction.VB {R q:ℕ} (I:ArithmeticInstruction R)
    (x:(Fin R×Fin q) → Bool) (hx:I.Safe q (dC x)):
    dC (I.wordStep x)=I.natStep (dC x):=by
  funext i
  by_cases hi:i=I.destination
  · subst i
    have hw:(fun j=> I.wordStep x (I.destination,j))=
        I.operation.wordValue (fun j=> x (I.first,j)) (fun j=> x (I.second,j)):=by
      funext j
      exact if_pos rfl
    change af (fun j=> I.wordStep x (I.destination,j))=_
    rw [hw,WordOp.xj _ _ _ hx.1]
    change I.operation.natValue (dC x I.first) (dC x I.second) % 2^q=_
    rw [Zbj hx.2]
    exact (ZaK I.destination
      (I.operation.natValue (dC x I.first) (dC x I.second)) (dC x)).symm
  · have hw:(fun j=> I.wordStep x (i,j))=(fun j=> x (i,j)):=by
      funext j
      exact if_neg hi
    change af (fun j=> I.wordStep x (i,j))=_
    rw [hw]
    change dC x i=Zag (dC x) I.destination _ i
    exact (Zax hi _ _).symm
lemma Ax {R q:ℕ} (ops:List (ArithmeticInstruction R))
    (x:(Fin R×Fin q) → Bool) (hs:ArithmeticSafe q ops (dC x)):
    dC (tE ops x)=bS ops (dC x):=by
  induction ops generalizing x with
  | nil=> rfl
  | cons I ops ih=>
    change dC (tE ops (I.wordStep x))=
      bS ops (I.natStep (dC x))
    rw [← I.VB x hs.1]
    apply ih
    rw [I.VB x hs.1]
    exact hs.2
end BooleanPrograms
end
section
namespace BooleanPrograms
lemma ArithmeticSafe.mono {R:ℕ} {q Q:ℕ} (h:q ≤ Q)
    (ops:List (ArithmeticInstruction R)) (x:Fin R → ℕ)
    (hs:ArithmeticSafe q ops x):ArithmeticSafe Q ops x:=by
  induction ops generalizing x with
  | nil=> trivial
  | cons I ops ih=>
    exact ⟨⟨hs.1.1,hs.1.2.trans_le (Zbo (by decide) h)⟩,ih _ hs.2⟩
end BooleanPrograms
end
section
end
section
open scoped BigOperators
end
section
end
section
end
section
end
section
set_option maxHeartbeats 1000000
open BooleanPrograms
end
section
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
end
section
end
section
end
section
end
section
set_option maxHeartbeats 1000000
open BooleanPrograms
end
section
namespace BooleanPrograms
lemma Ld {R:ℕ} (d:Fin R) (sources:List (Fin R))
    (x:Fin R → ℕ) (hd:∀ j ∈ sources,j ≠ d):
    bS (kq d sources) x d=x d*(sources.map x).prod:=by
  induction sources generalizing x with
  | nil=> simp [kq,bS]
  | cons j sources ih=>
    let y:=(kz d j).natStep x
    change bS (kq d sources) y d=_
    rw [ih y (by intro k hk;exact hd k (by simp [hk]))]
    have hm:sources.map y=sources.map x:=by
      apply List.map_congr_left
      intro k hk
      exact Zax (hd k (by simp [hk])) _ _
    rw [hm]
    have hy:y d=x d*x j:=by simp [y,kz,ArithmeticInstruction.natStep,WordOp.natValue]
    rw [hy]
    simp only [ZcE,Zcc,mul_assoc]
lemma NS {R:ℕ} (d:Fin R) (sources:List (Fin R))
    (x:Fin R → ℕ) (B N t L:ℕ) (hB:1 ≤ B) (hN:t+sources.length ≤ N)
    (ZY:B^N < 2^L) (hx:x d ≤ B^t)
    (hs:∀ j ∈ sources,x j ≤ B) (hd:∀ j ∈ sources,j ≠ d):
    ArithmeticSafe L (kq d sources) x:=by
  induction sources generalizing x t with
  | nil=> trivial
  | cons j sources ih=>
    have hprod:x d*x j ≤ B^(t+1):=by
      rw [pow_succ]
      exact Zdf hx (hs j (by simp))
    have hlt:x d*x j < 2^L:=hprod.trans_lt
      ((Zbo hB (by simp only [ZaD] at hN;omega)).trans_lt ZY)
    change (True ∧ x d*x j < 2^L) ∧
      ArithmeticSafe L (kq d sources) ((kz d j).natStep x)
    refine ⟨⟨trivial,hlt⟩,?_⟩
    apply ih _ (t+1) (by simp only [ZaD] at hN;omega)
    · simpa [kz,ArithmeticInstruction.natStep,WordOp.natValue] using hprod
    · intro k hk
      rw [show (kz d j).natStep x k=x k from Zax (hd k (by simp [hk])) _ _]
      exact hs k (by simp [hk])
    · intro k hk;exact hd k (by simp [hk])
end BooleanPrograms
end
section
namespace BooleanPrograms
attribute [-simp] bool_false bool_true
lemma T9 {N L:ℕ} (x:(Fin N×Fin L) → Bool) (hL:0 < L):
    dC (rR x)=ZbQ 1 (fun i=> af (fun j=> x (i,j))):=by
  funext r
  cases r using ZbQ with
  | zero=>
    change af (fun j:Fin L=> Zay 1 j.val)=1
    rw [Bc,Zbj]
    exact ZeQ hL.ne'
  | succ i=> rfl
lemma Fz {N L:ℕ} (x:(Fin N×Fin L) → Bool) (B:ℕ)
    (hB:1 ≤ B) (hL:0 < L) (ZY:B^N < 2^L)
    (hx:∀ i,af (fun j=> x (i,j)) ≤ B):
    af (tx x)=∏ i:Fin N,af (fun j=> x (i,j)):=by
  let v:Fin (N+1) → ℕ:=ZbQ 1 (fun i=> af (fun j=> x (i,j)))
  have hv:dC (rR x)=v:=T9 x hL
  have aav:∀ j ∈ ZbF (fun i:Fin N=> i.succ),j ≠ (0:Fin (N+1)):=by
    intro j hj
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hj
    exact Fin.succ_ne_zero i
  have hs:ArithmeticSafe L (mb N) v:=by
    apply NS 0 _ v B N 0 L hB
    · simp
    · exact ZY
    · rfl
    · intro j hj
      obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hj
      exact hx i
    · exact aav
  have he:=congrFun (Ax (mb N) (rR x)
    (by rwa [hv])) 0
  rw [hv] at he
  change af (tx x)=bS (mb N) v 0 at he
  rw [mb,Ld _ _ _ aav] at he
  simp only [v,ZeR,one_mul,Zet,List.prod_ofFn,Zbe,Zeu] at he
  exact he
end BooleanPrograms
end
section
open QAlgorithms
open scoped BigOperators
namespace BooleanPrograms
attribute [-simp] bool_false bool_true
lemma A1 {q:ℕ} (b:Fin q → Bool):g8 b ≤ q:=by
  calc
    _ ≤ ∑ i:Fin q,1:=ZbV (fun i hi=> by cases b i <;> decide)
    _=q:=by simp
end BooleanPrograms
end
section
open QAlgorithms
open scoped BigOperators
namespace BooleanPrograms
attribute [-simp] bool_false bool_true
end BooleanPrograms
end
section
open Matrix
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise
end
section
open Matrix
open scoped Matrix ComplexConjugate MatrixOrder ComplexOrder InnerProductSpace
end
section
open Matrix
open scoped Matrix ComplexConjugate MatrixOrder ComplexOrder Matrix.Norms.Elementwise
end
section
open Matrix
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise ENNReal
end
section
open Matrix
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise ENNReal
end
section
open Matrix
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise ENNReal
end
section
open Matrix
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise ENNReal
end
section
open Matrix
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise ENNReal
end
section
open Matrix
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise ENNReal
end
section
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
lemma P6 (lam:YoungDiagram):
    Zaa (SYT lam)=QAlgorithms.Papers.Independent.Next46.P26.tableauCount lam:=
  (ZcF (hookTableauxEquiv lam)).symm
lemma Gr (lam:YoungDiagram):
    (Zaa (SYT lam):ℚ)=(lam.cells.card.factorial:ℚ)/
      Zfc lam:=by
  rw [P6]
  exact QAlgorithms.Papers.Independent.Next46.P26.hookLengthFormula lam
lemma CA {n:ℕ} (lam:Shape n):
    (spechtDim lam:ℚ)=(n.factorial:ℚ)/
      Zfc lam.val:=by
  rw [qT,Gr]
  have hn:lam.val.cells.card=n:=lam.property.1
  rw [hn]
lemma hookProduct_eq_natural (lam:YoungDiagram):
    Zfc lam=(cB lam:ℚ):=by
  simp only [Zfc,cB,Nat.cast_prod]
lemma BC (lam:YoungDiagram):0 < cB lam:=by
  apply ZdT
  intro z hz
  change 0 < 1+_+_
  omega
end
section
open QAlgorithms Matrix
end
section
open QAlgorithms Matrix
end
section
end
section
open QAlgorithms Matrix
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
lemma zL {a b:Type} [Fintype a] [DecidableEq a]
    (e:a ≃ a) (A:Matrix a b ℂ):
    (ah e:Op a)*A=A.submatrix e.symm id:=by
  ext x y
  simp only [Zav,eo,ite_mul,one_mul,zero_mul,
    ← e.symm_apply_eq,ZaY,id_eq]
  simp
end
section
open QAlgorithms
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
variable {a b:Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
lemma unitaryExtension_intertwines (P:Matrix b a ℂ) (hP:Pᴴ*P=1)
    (U:Op a):bh P U*P=P*U:=by
  unfold bh
  rw [Zfe,Zad,hP,ZaO,Zff,ZaF,
    Zad,hP,ZaO,sub_self,add_zero]
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
lemma UY (z w:ℂ):m6 z w=0 ↔ z=0 ∧ w=0:=by
  rw [m6,Real.sqrt_eq_zero (add_nonneg (Zfg z) (Zfg w)),
    add_eq_zero_iff_of_nonneg (Zfg z) (Zfg w),
    Complex.normSq_eq_zero,Complex.normSq_eq_zero]
lemma givensUnitary_mulVec (z w:ℂ):
    (qG z w:Op Bool)*ᵥ(fun i=> if i then w else z)=
      (fun i=> if i then 0 else (m6 z w:ℂ)):=by
  by_cases h:m6 z w=0
  · obtain ⟨rfl,rfl⟩:=(UY z w).mp h
    simp [qG,m6]
  · have hr:(m6 z w:ℂ)≠0:=by exact_mod_cast h
    have hs:(m6 z w:ℂ)^2=star z*z+star w*w:=by
      change (m6 z w:ℂ)^2=starRingEnd ℂ z*z+starRingEnd ℂ w*w
      rw [← ZfQ,← ZfQ]
      exact_mod_cast pairRadius_sq z w
    funext i
    cases i
    · simp only [qG,dif_neg h,qr,qX,
        ZbH,dotProduct,ZdX,Zbf,if_false,if_true]
      field_simp
      linear_combination -hs
    · simp only [qG,dif_neg h,qr,qX,
        ZbH,dotProduct,ZdX,Zbf,if_false,if_true,star_div₀,star_star,
        Zcs,Zdi,map_star,Complex.conj_conj]
      ring
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
variable {a b:Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
lemma yU (e:a ↪ b) (v:b → ℂ) (i:a):
    ((aa e)ᴴ*ᵥv) i=v (e i):=by
  simp [ZbH,dotProduct,ZaH,aa]
lemma Ki (e:a ↪ b) (v:a → ℂ) (i:a):
    (aa e*ᵥv) (e i)=v i:=by
  simp [ZbH,dotProduct,aa,e.injective.eq_iff]
lemma HU (e:a ↪ b) (v:a → ℂ) (i:b)
    (hi:∀ j,e j≠i):(aa e*ᵥv) i=0:=by
  simp [ZbH,dotProduct,aa,fun j=> Zbg (hi j)]
lemma xp (e:a ↪ b) (U:Op a) (v:b → ℂ) (i:a):
    (bh (aa e) U*ᵥv) (e i)=
      (U*ᵥ(fun j=> v (e j))) i:=by
  have hv:(aa e)ᴴ*ᵥv=(fun j=> v (e j)):=
    funext (yU e v)
  simp only [bh,Matrix.add_mulVec,Matrix.sub_mulVec,ZbW,
    ← Zap,hv,Pi.add_apply,Pi.sub_apply,Ki]
  ring
lemma za (e:a ↪ b) (U:Op a) (v:b → ℂ) (i:b)
    (hi:∀ j,e j≠i):(bh (aa e) U*ᵥv) i=v i:=by
  simp only [bh,Matrix.add_mulVec,Matrix.sub_mulVec,ZbW,
    ← Zap,Pi.add_apply,Pi.sub_apply,HU e _ i hi]
  ring
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
lemma matrix_mulVec_basisColumn {a b:Type} [Fintype a] [DecidableEq a]
    (A:Matrix b a ℂ) (j:a):A*ᵥbasisColumn j=(fun i=> A i j):=by
  funext i
  simp [ZbH,dotProduct,ak]
lemma inclusionMatrix_mulVec_basisColumn {a b:Type} [Fintype a] [DecidableEq a]
    [DecidableEq b] (e:a ↪ b) (j:a):
    aa e*ᵥbasisColumn j=ak (e j):=by
  rw [matrix_mulVec_basisColumn]
  funext i
  simp [aa,ak,eq_comm]
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
end
section
open QAlgorithms Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
end
section
open QAlgorithms Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
end
section
open QAlgorithms
open scoped BigOperators
namespace BooleanPrograms
attribute [-simp] bool_false bool_true
lemma PJ {q:ℕ} (x y:Fin q → Bool):
    mZ x y=true ↔ af x=af y:=by
  rw [kR,(jV q).eq_iff]
end BooleanPrograms
end
section
open QAlgorithms Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise BigOperators
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
variable (a:Type) [Fintype a] [DecidableEq a]
variable {a}
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise BigOperators
lemma VL {a:Type} [Fintype a] [DecidableEq a] (v:a → ℂ):
    ∑ i,v i • ak i=v:=by
  funext j
  simp [ak]
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
lemma Bg {a b:Type} [Fintype a] [Fintype b]
    [DecidableEq a] [DecidableEq b] (P:Zab b ℂ)
    (E F:Matrix b a ℂ) (U:Op a) (hPE:(P:Op b)*E=F):
    (P:Op b)*bh E U=bh F U*(P:Op b):=by
  have hP:(P:Op b)ᴴ*(P:Op b)=1:=P.property.1
  have hFP:Fᴴ*(P:Op b)=Eᴴ:=by
    rw [← hPE,ZaN,Zad,hP,ZaO]
  unfold bh
  rw [Matrix.mul_add,Zfe,Matrix.mul_sub,Zff,ZaO,ZaF]
  congr 1
  · calc
      (P:Op b)*(E*U*Eᴴ)=((P:Op b)*E)*U*Eᴴ:=by simp only [Zad]
      _=F*U*(Fᴴ*(P:Op b)):=by rw [hPE,hFP]
      _=(F*U*Fᴴ)*(P:Op b):=by simp only [Zad]
  · congr 1
    calc
      (P:Op b)*(E*Eᴴ)=((P:Op b)*E)*Eᴴ:=by rw [Zad]
      _=F*(Fᴴ*(P:Op b)):=by rw [hPE,hFP]
      _=(F*Fᴴ)*(P:Op b):=by rw [Zad]
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
lemma wG {a b c:Type} [Fintype b] [DecidableEq b]
    (A:Matrix a b ℂ) (e:c ↪ b):A*aa e=A.submatrix id e:=by
  ext i j
  simp [Zav,aa,ZaY]
lemma inclusion_mul_inclusion {a b c:Type} [Fintype b] [DecidableEq b] [DecidableEq a]
    (e:b ↪ a) (f:c ↪ b):aa e*aa f=aa (f.trans e):=by
  rw [wG]
  rfl
lemma liftWireMatrix_attach_intertwines {v w:ℕ} (e:Fin v ↪ Fin w)
    (e₀:aS e → Bool) (A:Op (Bits v)):
    aP e A*aa (aJ e e₀)=aa (aJ e e₀)*A:=by
  ext x y
  rw [wG]
  simp only [ZaY,id_eq,jb]
  have hs:=aR e e₀ y
  have adT:(fun i=> aJ e e₀ y (e i))=y:=congrArg ZaU hs
  have henv:(fun i:aS e=> aJ e e₀ y i.val)=e₀:=congrArg Zbb hs
  rw [adT,henv]
  have he (z:Bits v):x=aJ e e₀ z ↔
      (fun i=> x (e i))=z ∧ (fun i:aS e=> x i.val)=e₀:=by
    rw [← (aU e).injective.eq_iff,aR,ZbM]
    rfl
  simp only [Zav,aa,he,ite_mul,one_mul,zero_mul]
  by_cases hx:(fun i:aS e=> x i.val)=e₀
  · simp only [hx,and_true,if_true]
    simp
  · simp only [hx,and_false,if_false,Zbh]
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
end
section
set_option maxHeartbeats 1000000
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
end
section
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma aad (n:ℕ) (x:HookGrid n → Bool) (c:HookGrid n):0 < pS n x c:=by
  unfold pS
  split_ifs <;> omega
lemma aat (n:ℕ) (x:HookGrid n → Bool) (c:HookGrid n):pS n x c ≤ 2*n+1:=by
  have hr:=A1 (l1 c x)
  have hc:=A1 (l2 c x)
  unfold pS
  split_ifs <;> omega
lemma gridHookWord_value {n:ℕ} (L:ℕ) (x:HookGrid n → Bool) (c:HookGrid n)
    (hL:2*n+1 < 2^L):af (sY L x c)=pS n x c:=by
  have hr:=A1 (l1 c x)
  have hc:=A1 (l2 c x)
  have hrL:g8 (l1 c x) < 2^L:=by omega
  have hcL:g8 (l2 c x) < 2^L:=by omega
  have h1L:1 < 2^L:=by omega
  by_cases hx:x c=true
  · have hw:sY L x c=r8
        (r8 (fun j:Fin L=> Zay (g8 (l1 c x)) j.val)
          (fun j:Fin L=> Zay (g8 (l2 c x)) j.val) false)
        (fun j=> Zay 1 j.val) false:=by funext j;exact if_pos hx
    rw [hw,FZ,FZ,dL hrL,dL hcL,dL h1L]
    simp only [jD,Zbf,if_false,ZbG]
    have hs:g8 (l1 c x)+g8 (l2 c x) < 2^L:=by omega
    rw [Zbj hs,Zbj (by omega)]
    simp only [pS,if_pos hx]
    omega
  · have hw:sY L x c=(fun j:Fin L=> Zay 1 j.val):=by
      funext j;exact if_neg hx
    rw [hw,dL h1L,pS,if_neg hx]
end
section
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
lemma yY {lam:YoungDiagram} (T:SYT lam) (i:Adjacent lam.cells.card):
    qY (g0 T i)=lI i T:=rfl
lemma z6 {lam:YoungDiagram} (T:SYT lam) (i:Adjacent lam.cells.card):
    sy (g0 T i) ↔ lS T i:=by
  unfold sy lS
  rw [yY]
  simp only [g0,oD]
  constructor
  · rintro ⟨hr,hc,hd⟩
    exact ⟨fun he=> hr (Zak he),fun he=> hc (Zak he)⟩
  · rintro ⟨hr,hc⟩
    exact ⟨fun he=> hr (congrArg (fun z:Fin lam.cells.card=> z.val) he),
      fun he=> hc (congrArg (fun z:Fin lam.cells.card=> z.val) he),rg i T⟩
lemma Hh {lam:YoungDiagram} (T:SYT lam) (i:Adjacent lam.cells.card):
    l6 (g0 T i)=gJ i T:=by
  by_cases hp:lS T i
  · rw [l6,if_pos ((z6 T i).mpr hp),yY]
    rfl
  · have ac8:¬sy (g0 T i):=fun h=> hp ((z6 T i).mp h)
    rw [l6,if_neg ac8,yY]
    simp only [lS,not_and_or,not_not] at hp
    rcases hp with hr|hc
    · have he:lI i T=1:=sC T.val i hr
      norm_num [he,gJ]
    · have he:lI i T=-1:=tableau_adjacent_column_content T.val i hc
      norm_num [he,gJ]
lemma VJ {lam:YoungDiagram} (T:SYT lam) (i:Adjacent lam.cells.card):
    oR (g0 T i)=k3 i T:=by
  simp only [oR,k3,Hh]
lemma SB {lam:YoungDiagram} (T:SYT lam) (i:Adjacent lam.cells.card):
    j6 (g0 T i)=g0 (f8 i T) i:=by
  by_cases hp:lS T i
  · rw [j6,if_pos ((z6 T i).mpr hp),qa i T hp]
    apply ZaA <;> apply ZaA <;> apply Zak
    all_goals simp only [g0,oD,swapStandardTableau_lower,swapStandardTableau_upper]
    all_goals rfl
  · have ac8:¬sy (g0 T i):=fun h=> hp ((z6 T i).mp h)
    rw [j6,if_neg ac8,si i T hp]
end
section
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma R5 {n:ℕ} (lam:YoungDiagram) (hn:lam.cells.card ≤ n) (c:HookGrid n):
    g8 (l1 c (diagramHookGrid n lam))=
      (lam.cells.filter (fun z=> z.1=c.1.val ∧ c.2.val < z.2)).card:=by
  rw [rz]
  apply Zfj (fun j _=> (c.1.val,j.val))
  · intro j hj
    have hj':c.2 < j ∧ (c.1.val,j.val) ∈ lam.cells:=by
      simpa [l1,diagramHookGrid] using (Finset.mem_filter.mp hj).2
    exact Finset.mem_filter.mpr ⟨hj'.2,rfl,hj'.1⟩
  · intro j hj k hk he
    exact Zak (congrArg Zbb he)
  · intro z hz
    have hz':=Finset.mem_filter.mp hz
    have hcol:z.2 < n:=(youngCell_col_lt_card lam z hz'.1).trans_le hn
    let j:Fin n:=⟨z.2,hcol⟩
    have hm:j ∈ Finset.univ.filter (fun j=> l1 c (diagramHookGrid n lam) j=true):=by
      apply Finset.mem_filter.mpr
      refine ⟨Zat _,?_⟩
      simp only [l1,diagramHookGrid]
      have hcj:c.2 < j:=hz'.2.2
      rw [if_pos hcj]
      apply decide_eq_true
      simpa only [j,← hz'.2.1] using hz'.1
    exact ⟨j,hm,ZaA hz'.2.1.symm rfl⟩
lemma R6 {n:ℕ} (lam:YoungDiagram) (hn:lam.cells.card ≤ n) (c:HookGrid n):
    g8 (l2 c (diagramHookGrid n lam))=
      (lam.cells.filter (fun z=> z.2=c.2.val ∧ c.1.val < z.1)).card:=by
  rw [rz]
  apply Zfj (fun j _=> (j.val,c.2.val))
  · intro j hj
    have hj':c.1 < j ∧ (j.val,c.2.val) ∈ lam.cells:=by
      simpa [l2,diagramHookGrid] using (Finset.mem_filter.mp hj).2
    exact Finset.mem_filter.mpr ⟨hj'.2,rfl,hj'.1⟩
  · intro j hj k hk he
    exact Zak (congrArg ZaU he)
  · intro z hz
    have hz':=Finset.mem_filter.mp hz
    have hrow:z.1 < n:=(youngCell_row_lt_card lam z hz'.1).trans_le hn
    let j:Fin n:=⟨z.1,hrow⟩
    have hm:j ∈ Finset.univ.filter (fun j=> l2 c (diagramHookGrid n lam) j=true):=by
      apply Finset.mem_filter.mpr
      refine ⟨Zat _,?_⟩
      simp only [l2,diagramHookGrid]
      have hcj:c.1 < j:=hz'.2.2
      rw [if_pos hcj]
      apply decide_eq_true
      simpa only [j,← hz'.2.1] using hz'.1
    exact ⟨j,hm,ZaA rfl hz'.2.1.symm⟩
lemma Y8 {n:ℕ} (lam:YoungDiagram) (hn:lam.cells.card ≤ n) (c:HookGrid n):
    pS n (diagramHookGrid n lam) c=
      if (c.1.val,c.2.val) ∈ lam.cells then
        ZfU lam (c.1.val,c.2.val) else 1:=by
  unfold pS diagramHookGrid
  simp only [decide_eq_true_eq]
  split_ifs
  · change 1+g8 (l1 c (diagramHookGrid n lam))+g8 (l2 c (diagramHookGrid n lam))=_
    rw [R5 lam hn c,R6 lam hn c]
    rfl
  · rfl
lemma Tn {n:ℕ} (lam:YoungDiagram) (hn:lam.cells.card ≤ n):
    (∏ c:HookGrid n,pS n (diagramHookGrid n lam) c)=cB lam:=by
  simp only [Y8 lam hn]
  let S:Finset (HookGrid n):=Finset.univ.filter (fun c=> (c.1.val,c.2.val)∈lam.cells)
  have hs:(∏ c:HookGrid n,if (c.1.val,c.2.val)∈lam.cells then
        ZfU lam (c.1.val,c.2.val) else 1)=
      ∏ c ∈ S,ZfU lam (c.1.val,c.2.val):=by
    simp only [S,Finset.prod_filter]
  rw [hs]
  unfold cB
  apply Finset.prod_bij (fun c _=> (c.1.val,c.2.val))
  · intro c hc
    exact (Finset.mem_filter.mp hc).2
  · intro c hc d hd he
    exact ZaA (Zak (congrArg ZaU he)) (Zak (congrArg Zbb he))
  · intro z hz
    let c:HookGrid n:=
      (⟨z.1,(youngCell_row_lt_card lam z hz).trans_le hn⟩,
       ⟨z.2,(youngCell_col_lt_card lam z hz).trans_le hn⟩)
    exact ⟨c,Finset.mem_filter.mpr ⟨Zat _,hz⟩,rfl⟩
  · intro c hc
    rfl
end
section
namespace HookContent
end HookContent
end
section
namespace HookContent
end HookContent
end
section
namespace HookContent
end HookContent
end
section
open QAlgorithms.Papers.Independent.Renew46.P26
lemma xe {N:ℕ} (T:YoungTableau N):aQ T N le_rfl=T:=by
  apply ZaC
  funext i
  rfl
lemma EU {N:ℕ} (T:YoungTableau N) (n k:ℕ) (hn:n ≤ N) (hk:k ≤ n):
    aQ (aQ T n hn) k hk=aQ T k (hk.trans hn):=by
  apply ZaC
  funext i
  rfl
end
section
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
lemma Co {mu lam:YoungDiagram} (h:YoungEdge mu lam) (x:V lam) (T:SYT mu):
    iE h x T=x (ba h T):=rfl
lemma Ni {mu lam:YoungDiagram} (h:YoungEdge mu lam) (T:SYT mu):
    iE h (vT (ba h T))=vT T:=by
  ext U
  simp only [Co,vT,Finsupp.single_apply,(appendStandardTableau_injective h).eq_iff]
lemma Ow {mu lam:YoungDiagram} (h:YoungEdge mu lam)
    (i:Adjacent mu.cells.card) (x:V lam):
    iE h (sigma lam i.val.val x)=sigma mu i.val.val (iE h x):=by
  ext T
  rw [Co,wm i]
  have hi:(vH h i).val.val=i.val.val:=rfl
  rw [← hi,wm]
  rw [sM,tg,← sA]
  rfl
lemma Hb (mu lam:YoungDiagram) (h:YoungEdge mu lam)
    (n:ℕ) (hm:mu.cells.card=n) (hl:lam.cells.card=n+1)
    (g:Zae (Fin n)) (x:V lam):
    iE h (gP lam (n+1) hl
      (g.viaEmbedding (Zcl (Zch n))) x)=
      gP mu n hm g (iE h x):=by
  apply symmetricGroup_intertwines_of_adjacent n
    ((gP lam (n+1) hl).comp (ZfV (Zcl (Zch n))))
    (gP mu n hm) (iE h) _ g x
  intro i y
  change iE h (gP lam (n+1) hl
    ((adjacentPerm i).viaEmbedding (Zcl (Zch n))) y)=_
  rw [prefix_adjacentPerm,oe,oe]
  exact Ow h (castAdjacent hm.symm i) y
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
lemma tensor_perm_natural (n k d:ℕ) (W:Matrix (Fin d) (Fin k) ℂ)
    (π:Zae (Fin n)):
    tensor n W * Zcp k n π=
      Zcp d n π * tensor n W:=by
  have he (i j:Word n d):i=j ∘ π.symm ↔ j=i ∘ π:=by
    constructor <;> intro h <;> subst_vars <;> funext t <;> simp
  ext i j
  simp only [Zav,Zcp,ZdR]
  simp only [mul_ite,mul_one,mul_zero,Zcg,Zat,if_true]
  simp_rw [he]
  simp only [ite_mul,one_mul,zero_mul,Zcg,Zat,if_true]
  simp only [tensor,Zbe]
  simpa using (Equiv.prod_comp π (fun t=> W (i t) (j (π.symm t)))).symm
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
lemma UO {G:Type} [Group G] {d:ℕ}
    (r:G →* Zab (Fin d) ℂ) (g h:G):
    (r (h*g*h⁻¹):Op (Fin d)).trace=(r g:Op (Fin d)).trace:=by
  simp only [map_mul,ZbA]
  rw [Zdg,← ZbA,← map_mul,inv_mul_cancel,
    map_one,Zdl,ZaF]
lemma Rd {G:Type} [Group G] [Fintype G] {d:ℕ}
    (r:G →* Zab (Fin d) ℂ) (f:G → ℂ)
    (hf:∀ g h,f (h*g*h⁻¹)=f g) (h:G):
    (∑ g,f g • (r g:Op (Fin d))) * (r h:Op (Fin d))=
      (r h:Op (Fin d)) * ∑ g,f g • (r g:Op (Fin d)):=by
  simp only [Zct,ZeC,ZaM,ZdC]
  have he:=(MulAut.conj h).toEquiv.sum_comp
    (fun g=> f g • ((r g:Op (Fin d)) * (r h:Op (Fin d))))
  rw [← he]
  apply Zaj rfl
  intro g _
  change f (h*g*h⁻¹) • ((r (h*g*h⁻¹):Op (Fin d)) * (r h:Op (Fin d)))=_
  rw [hf]
  congr 1
  rw [← ZbA,← map_mul]
  simp only [mul_assoc,inv_mul_cancel,mul_one,map_mul,ZbA]
lemma y6 {n:ℕ} (hn:0 < n) (κ:SpechtModel n) (lam:Shape n):
    0 < spechtDim lam:=((spechtModel_properties n hn κ).1 lam).1
lemma UH {n:ℕ} (κ:SpechtModel n) (lam:Shape n):
    ZaR lam 1=(spechtDim lam:ℂ):=by
  rw [← nN κ lam 1,map_one]
  simp
lemma X0 {n:ℕ} (hn:0 < n) (κ:SpechtModel n) (lam mu:Shape n):
    (n.factorial:ℂ)⁻¹ * ∑ g:Zae (Fin n),
      ZaR lam g * ZaR mu g⁻¹=
      if lam=mu then 1 else 0:=by
  have hN:(n.factorial:ℂ) ≠ 0:=Nat.cast_ne_zero.mpr (ZdZ n)
  have hl:(spechtDim lam:ℂ) ≠ 0:=Nat.cast_ne_zero.mpr (ZcG (y6 hn κ lam))
  have hm:(spechtDim mu:ℂ) ≠ 0:=Nat.cast_ne_zero.mpr (ZcG (y6 hn κ mu))
  by_cases h:lam=mu
  · subst mu
    rw [if_pos rfl]
    have hp:=(ZeD lam).2.2.1
    have he:=congrArg (fun A:Op (Word n n)=> A id id) hp
    rw [rI,isotypic_identity_entry,UH κ] at he
    have hs:(∑ g:Zae (Fin n),ZaR lam g *
        ZaR lam g⁻¹)=(n.factorial:ℂ):=by
      apply mul_left_cancel₀ (mul_ne_zero (div_ne_zero hl hN) (div_ne_zero hl hN))
      rw [he]
      field_simp
    rw [hs,inv_mul_cancel₀ hN]
  · rw [if_neg h]
    have hp:=(ZeD lam).2.2.2.1 mu (Zbg h)
    have he:=congrArg (fun A:Op (Word n n)=> A id id) hp
    rw [rI,ZeE] at he
    have hs:=(mul_eq_zero.mp he).resolve_left
      (mul_ne_zero (div_ne_zero hl hN) (div_ne_zero hm hN))
    rw [hs,mul_zero]
lemma J1 {n:ℕ} (hn:0 < n) (κ:SpechtModel n)
    (lam mu:Shape n):
    ((spechtDim lam:ℂ) / (n.factorial:ℂ)) •
      (∑ g:Zae (Fin n),ZaR lam g⁻¹ •
        (κ.action mu g:Op (Fin (spechtDim mu))))=
      if lam=mu then 1 else 0:=by
  let B:Op (Fin (spechtDim mu)):=∑ g:Zae (Fin n),
    ZaR lam g⁻¹ • (κ.action mu g:Op (Fin (spechtDim mu)))
  have acp (g h:Zae (Fin n)):
      ZaR lam (h*g*h⁻¹)⁻¹=
        ZaR lam g⁻¹:=by
    rw [← nN κ,← nN κ]
    simpa only [_root_.mul_inv_rev,inv_inv,mul_assoc] using UO (κ.action lam) g⁻¹ h
  obtain ⟨c,hc⟩:=matrix_schur_scalar (κ.action mu) ((spechtModel_properties n hn κ).1 mu)
    B (Rd (κ.action mu) _ acp)
  have ht:=congrArg ZdA hc
  simp only [B,Zfk,Zfa,nN,
    smul_eq_mul,Matrix.trace_one,Zan] at ht
  have hi:=X0 hn κ mu lam
  have hs:∑ g:Zae (Fin n),ZaR lam g⁻¹ *
      ZaR mu g=c * (spechtDim mu:ℂ):=by
    simpa only [mul_comm] using ht
  simp_rw [mul_comm (ZaR mu _) _] at hi
  rw [hs] at hi
  have hN:(n.factorial:ℂ) ≠ 0:=Nat.cast_ne_zero.mpr (ZdZ n)
  have hmu:(spechtDim mu:ℂ) ≠ 0:=Nat.cast_ne_zero.mpr (ZcG (y6 hn κ mu))
  change ((spechtDim lam:ℂ) / (n.factorial:ℂ)) • B=_
  rw [hc,smul_smul]
  by_cases h:lam=mu
  · subst mu
    rw [if_pos rfl] at hi ⊢
    have ab5:(spechtDim lam:ℂ) / (n.factorial:ℂ) * c=1:=by
      linear_combination hi
    rw [ab5,one_smul]
  · rw [if_neg h]
    rw [if_neg (Zbg h)] at hi
    have hc0:c=0:=by
      apply (mul_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left (inv_ne_zero hN))).resolve_right hmu
    rw [hc0,mul_zero,zero_smul]
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
lemma WK (n:ℕ):(vk n).colLen 0 ≤ 1:=by
  rw [YoungDiagram.colLen_eq_card]
  have hs:(vk n).col 0 ⊆ {(0,0)}:=by
    intro p hp
    have hh:=YoungDiagram.mem_col_iff.mp hp
    obtain ⟨j,hj,he⟩:=Finset.mem_image.mp hh.1
    subst p
    have hj0:j=0:=hh.2
    simp [hj0]
  simpa using Zby hs
lemma Ag {n:ℕ} (g:Zae (Fin n)):
    (∑ lam:Shape n,((spechtDim lam:ℂ) / (n.factorial:ℂ)) *
      ZaR lam g⁻¹)=if g=1 then 1 else 0:=by
  have hp:=(ZeD (wq n)).2.2.2.2.1
  have he:=congrArg (fun A:Op (Word n n)=> A id (fun t=> g t)) hp
  have Lr (lam:Shape n):ZcT lam id (fun t=> g t)=
      ((spechtDim lam:ℂ) / (n.factorial:ℂ)) * ZaR lam g⁻¹:=by
    simp [ZcT,Zcf,ZbJ,perm_entry_reversed,spechtDim]
  have hig:((id:Fin n → Fin n)=fun t=> g t) ↔ g=1:=by
    constructor
    · intro h
      apply ZcU
      intro t
      exact (congrFun h t).symm
    · rintro rfl
      rfl
  simpa only [ZbJ,Lr,Zbc,hig] using he
lemma Hk {n b:ℕ} (κ:SpechtModel n)
    (rB:Zae (Fin n) →* Zab (Fin b) ℂ):
    (∑ lam:Shape n,spechtDim lam * kr (κ.action lam) rB)=b:=by
  suffices hc:(∑ lam:Shape n,(spechtDim lam:ℂ) *
      (kr (κ.action lam) rB:ℂ))=(b:ℂ) by exact_mod_cast hc
  simp_rw [q9,Zea,Zan,nN]
  calc
    _=∑ g:Zae (Fin n),(rB g:Op (Fin b)).trace *
        ∑ lam:Shape n,((spechtDim lam:ℂ) / (n.factorial:ℂ)) *
          ZaR lam g⁻¹:=by
      simp only [ZaM,Zct,div_eq_mul_inv]
      rw [ZbX]
      apply Zaj rfl
      intro g _
      apply Zaj rfl
      intro lam _
      ring
    _=(b:ℂ):=by
      simp only [Ag,mul_ite,mul_one,mul_zero,
        Zcg,Zat,if_true,map_one,Zdl,
        Matrix.trace_one,Zan]
end
section
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
lemma NO {n N:ℕ} (T:YoungTableau N) (U:YoungTableau n)
    (hn:n ≤ N) (h:∀ i:Fin n,T.val (Zaz hn i)=U.val i)
    (k:ℕ) (hk:k ≤ n):
    aQ T k (hk.trans hn)=aQ U k hk:=by
  apply ZaC
  funext i
  exact h (Zaz hk i)
lemma RB {mu lam:YoungDiagram} (h:YoungEdge mu lam)
    {n:ℕ} (hm:mu.cells.card=n) (hl:lam.cells.card=n+1) (T:SYT mu) (k:ℕ) (hk:k ≤ n):
    aQ (dc hl (ba h T).val) k (by omega)=
      aQ (dc hm T.val) k hk:=by
  apply NO _ _ (by omega) _ k hk
  intro i
  rw [jx,jx]
  exact rJ h hm hl T i
end
section
open BooleanPrograms
lemma To (n:ℕ):0 < fC n:=by unfold fC;omega
lemma Qv (n:ℕ):2*n+1 < 2^fC n:=by
  have h1:2*n+1 < 2^(2*n+1):=Zdk
  have h2:2*n+1 ≤ fC n:=by unfold fC;nlinarith
  exact h1.trans_le (Zbo (by decide) h2)
lemma Pj (n:ℕ):(2*n+1)^(n*n) < 2^fC n:=by
  have hb:2*n+1 ≤ 2^(2*n+2):=by
    have h:2*n+1 < 2^(2*n+1):=Zdk
    exact h.le.trans (Zbo (by decide) (by omega))
  have hp:=ZdY hb (n*n)
  rw [← pow_mul] at hp
  apply hp.trans_lt
  apply Zcr (by decide)
  unfold fC
  nlinarith
lemma E9 {n:ℕ} (x:HookGrid n → Bool):
    af (qk x)=∏ c:HookGrid n,pS n x c:=by
  have hfactor (i:Fin (n*n)):
      af (fun j=> sK x (i,j))=pS n x (finProdFinEquiv.symm i):=
    gridHookWord_value _ _ _ (Qv n)
  have h:=Fz (sK x) (2*n+1) (by omega)
    (To n) (Pj n)
    (by intro i;rw [hfactor];exact aat _ _ _)
  rw [show qk x=tx (sK x) from rfl,h]
  simp only [hfactor]
  exact Fintype.prod_equiv finProdFinEquiv.symm _ _ (fun _=> rfl)
end
section
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
end
section
open Matrix
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise ENNReal
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise ENNReal
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise ENNReal
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise ENNReal
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
end
section
set_option maxHeartbeats 1000000
open QAlgorithms Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise ENNReal
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
end
section
set_option maxHeartbeats 1000000
open BooleanPrograms
end
section
set_option maxHeartbeats 1000000
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
end
section
open QAlgorithms Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise ENNReal
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
end
section
open BooleanPrograms
end
section
open QAlgorithms Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise ENNReal
open BooleanPrograms
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
lemma pairRadius_natural_sqrt (p q:ℕ):
    m6 (Zac (p:ℝ):ℂ) (Zac (q:ℝ):ℂ)=Zac ((p+q:ℕ):ℝ):=by
  unfold m6
  rw [Complex.normSq_ofReal,Complex.normSq_ofReal]
  simp only [ZeS (ZbU _),Zcw]
lemma JM (p q:ℕ):
    (gI p q:Op Bool)*ᵥ
      (fun b=> if b then (Zac (q:ℝ):ℂ) else (Zac (p:ℝ):ℂ))=
      (fun b=> if b then 0 else (Zac ((p+q:ℕ):ℝ):ℂ)):=by
  simpa only [gI,pairRadius_natural_sqrt] using
    givensUnitary_mulVec (Zac (p:ℝ):ℂ) (Zac (q:ℝ):ℂ)
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
lemma Mr {a:Type} [Fintype a] [DecidableEq a]
    (i j:a) (hij:i ≠ j) (p q:ℕ) (v:a → ℂ)
    (hi:v i=(Zac (p:ℝ):ℂ)) (hj:v j=(Zac (q:ℝ):ℂ)):
    (gG i j p q:Op a)*ᵥv=
      fun k=> if k=i then (Zac ((p+q:ℕ):ℝ):ℂ) else if k=j then 0 else v k:=by
  have he:(fun b:Bool=> v (db i j hij b))=
      (fun b=> if b then (Zac (q:ℝ):ℂ) else (Zac (p:ℝ):ℂ)):=by
    funext b
    cases b <;> simp [db,hi,hj]
  have hfirst:=xp (db i j hij)
    (gI p q:Op Bool) v false
  have hsecond:=xp (db i j hij)
    (gI p q:Op Bool) v true
  rw [he,JM] at hfirst hsecond
  funext k
  by_cases hki:k=i
  · subst k
    simpa [gG,hij,cv,ke,db] using hfirst
  · by_cases hkj:k=j
    · subst k
      simpa [gG,hij,Zbg hij,cv,ke,db] using hsecond
    · have hn:∀ b:Bool,db i j hij b ≠ k:=by
        intro b
        cases b <;> simp [db,Zbg hki,Zbg hkj]
      rw [gG,dif_pos hij]
      change (bh (aa (db i j hij))
        (gI p q:Op Bool)*ᵥv) k=_
      rw [za _ _ _ _ hn,if_neg hki,if_neg hkj]
lemma IW {a:Type} [Fintype a] [DecidableEq a]
    (i:a) (w:a → ℕ) (p:ℕ) (js:List a) (hjs:js.Nodup) (hi:i ∉ js)
    (v:a → ℂ) (hvi:v i=(Zac (p:ℝ):ℂ))
    (hvj:∀ j ∈ js,v j=(Zac (w j:ℝ):ℂ)):
    ((eW i w p js).prod:Op a)*ᵥv=
      fun k=> if k=i then (Zac ((p+(js.map w).sum:ℕ):ℝ):ℂ) else if k ∈ js then 0 else v k:=by
  induction js generalizing p v with
  | nil=>
    simp only [eW,ZbN,Zdl,ZbW,
      List.map_nil,List.sum_nil,ZbG,Zcj,if_false]
    funext k
    by_cases hk:k=i <;> simp [hk,hvi]
  | cons j js ih=>
    have hij:i ≠ j:=by intro he;exact hi (by simp [he])
    have htail:i ∉ js:=fun hh=> hi (by simp [hh])
    have hnodup:=List.nodup_cons.mp hjs
    let u:=(gG i j p (w j):Op a)*ᵥv
    have hu:=Mr i j hij p (w j) v hvi (hvj j (by simp))
    change u=(fun k=> if k=i then (Zac ((p+w j:ℕ):ℝ):ℂ) else if k=j then 0 else v k) at hu
    have hui:u i=(Zac ((p+w j:ℕ):ℝ):ℂ):=by rw [hu];simp
    have adL:∀ k ∈ js,u k=(Zac (w k:ℝ):ℂ):=by
      intro k hk
      have hki:k ≠ i:=by intro he;subst k;exact htail hk
      have hkj:k ≠ j:=by intro he;subst k;exact hnodup.1 hk
      simpa only [hu,if_neg hki,if_neg hkj] using hvj k (by simp [hk])
    have ht:=ih (p+w j) hnodup.2 htail u hui adL
    rw [eW,Zdm,ZeF]
    change (((eW i w (p+w j) js).prod:Op a)*
      (gG i j p (w j):Op a))*ᵥv=_
    rw [← Zap]
    change ((eW i w (p+w j) js).prod:Op a)*ᵥu=_
    rw [ht]
    funext k
    simp only [ZcE,List.sum_cons,Zca]
    by_cases hki:k=i
    · simp only [hki,ite_true,Zdd]
    · by_cases hkj:k=j
      · subst k
        simp [hki,hnodup.1,hu]
      · by_cases hk:k ∈ js
        · simp [hki,hkj,hk]
        · simp [hki,hkj,hk,hu]
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
lemma Lc {a:Type} [Fintype a] [DecidableEq a] (i:a) (w:a → ℕ):
    ((eW i w (w i) (gU i)).prod:Op a)*ᵥ
      (fun j=> (Zac (w j:ℝ):ℂ))=
      (Zac ((∑ j,w j:ℕ):ℝ):ℂ) • ak i:=by
  have hi:i ∉ gU i:=by simp [gU]
  have hs:(gU i).Nodup:=(Finset.univ.erase i).nodup_toList
  have he:=IW i w (w i) (gU i) hs hi
    (fun j=> (Zac (w j:ℝ):ℂ)) rfl (by intro j hj;rfl)
  have hw:w i+((gU i).map w).sum=∑ j,w j:=by
    rw [gU,Finset.sum_map_toList]
    exact Finset.add_sum_erase _ w (Zat i)
  rw [hw] at he
  rw [he]
  funext j
  by_cases hj:j=i
  · simp [hj,ak]
  · have hj':j ∈ gU i:=by simp [gU,hj]
    simp [hj,hj',ak]
lemma RI {a:Type} [Fintype a] (w:a → ℕ):
    dk w=((Zac ((∑ j,w j:ℕ):ℝ):ℂ))⁻¹ •
      (fun j=> (Zac (w j:ℝ):ℂ)):=by
  funext j
  unfold dk
  rw [Real.sqrt_div (ZbU _)]
  simp only [Zco,smul_eq_mul,Complex.ofReal_div]
  ring
lemma IV {a:Type} [Fintype a] [DecidableEq a]
    (i:a) (w:a → ℕ) (hw:0 < ∑ j,w j):
    (jC i w:Op a)*ᵥbasisColumn i=dk w:=by
  let U:=(eW i w (w i) (gU i)).prod
  have abr:(Zac ((∑ j,w j:ℕ):ℝ):ℂ) ≠ 0:=by
    exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (by exact_mod_cast hw))
  have he:(U:Op a)*ᵥnaturalWeightState w=ak i:=by
    rw [RI,Zba,Lc,
      smul_smul,inv_mul_cancel₀ abr,one_smul]
  have he':=congrArg (fun v=> (U:Op a)ᴴ*ᵥv) he
  have hU:(U:Op a)ᴴ*(U:Op a)=1:=U.property.1
  rw [Zap,hU,ZbW] at he'
  exact he'.symm
end
section
lemma Vk {a:Type} [Fintype a] (H:a → ℕ) (hH:∀ i,0 < H i):
    0 < ip H:=ZdT (by intro i hi;exact hH i)
lemma Vl {a:Type} [Fintype a] (H:a → ℕ) (i:a):
    H i ∣ ip H:=Finset.dvd_prod_of_mem H (Zat i)
lemma zV {a:Type} [Fintype a] (H:a → ℕ) (mask:a → Bool)
    (hH:∀ i,0 < H i) (i:a):
    (dr H mask i:ℚ)=if mask i then (ip H:ℚ)/(H i:ℚ) else 0:=by
  unfold dr
  split_ifs
  · apply (eq_div_iff (Nat.cast_ne_zero.mpr (ZdO (hH i)))).mpr
    exact_mod_cast Nat.div_mul_cancel (Vl H i)
  · rfl
lemma commonDenominatorWeight_normalization {a:Type} [Fintype a]
    (H:a → ℕ) (mask:a → Bool) (A:ℕ) (hH:∀ i,0 < H i) (hA:0 < A)
    (abt:(∑ i:a,if mask i then (A:ℚ)/(H i:ℚ) else 0)=1):
    0 < ∑ i,dr H mask i ∧
      ∀ i,(dr H mask i:ℚ)/((∑ j,dr H mask j:ℕ):ℚ)=
        if mask i then (A:ℚ)/(H i:ℚ) else 0:=by
  have hD:(0:ℚ) < ip H:=by exact_mod_cast Vk H hH
  have hAR:(0:ℚ) < A:=by exact_mod_cast hA
  have hsum:((∑ j,dr H mask j:ℕ):ℚ)=(ip H:ℚ)/(A:ℚ):=by
    rw [Nat.cast_sum]
    calc
      _=((ip H:ℚ)/(A:ℚ))*∑ i:a,if mask i then (A:ℚ)/(H i:ℚ) else 0:=by
        rw [ZaM]
        apply Zaj rfl
        intro i hi
        rw [zV H mask hH i]
        split_ifs
        · field_simp
        · simp
      _=_:=by rw [abt,mul_one]
  have hpos:(0:ℚ) < ((∑ j,dr H mask j:ℕ):ℚ):=by
    rw [hsum]
    exact div_pos hD hAR
  refine ⟨by exact_mod_cast hpos,?_⟩
  intro i
  rw [hsum,zV H mask hH i]
  split_ifs
  · field_simp
  · simp
end
section
namespace BooleanPrograms
attribute [-simp] bool_false bool_true
end BooleanPrograms
end
section
set_option maxHeartbeats 1000000
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
end
section
set_option maxHeartbeats 1000000
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
end
section
open BooleanPrograms
lemma Cw {n:ℕ} (x:HookGrid n → Bool) (c:Fin (n*n)):
    0 < af (i3 x c):=by
  rw [i3,E9]
  apply ZdT
  intro d hd
  exact aad _ _ _
end
section
open Matrix
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
lemma Ss {n:ℕ} (lam:Shape (n+1)) (g:Zae (Fin n)):
    uM lam (g.viaEmbedding (Zcl (Zch n)))=
      ∑ mu:cO n lam.val,uM mu.val g:=by
  unfold uM
  rw [← (nV n lam.val lam.property.1).sum_comp]
  rw [Zcz]
  apply Zaj rfl
  intro mu hmu
  apply Zaj rfl
  intro T hT
  have he:=congrArg (fun x:V mu.val.val=> x T)
    (Hb mu.val.val lam.val mu.property n mu.val.property.1
      lam.property.1 g (vT (ba mu.property T)))
  rw [Ni] at he
  exact he
end
section
set_option maxHeartbeats 1000000
open Matrix
open QAlgorithms.Papers.Independent.Renew46.P26
lemma SW {n:ℕ} (g:Zae (Fin n)):
    g.viaEmbedding (Zcl (Zch n))=1 ↔ g=1:=by
  let e:=Zcl (Zch n)
  exact ⟨fun h=> Equiv.Perm.viaEmbeddingHom_injective e (h.trans (map_one (ZfV e)).symm),
    fun h=> by subst g;exact map_one (ZfV e)⟩
lemma SK {n:ℕ} (mu:Shape (n+1)) (lam:Shape n):
    (n.factorial:ℂ)⁻¹*∑ g:Zae (Fin n),
      ZaR mu (g.viaEmbedding (Zcl (Zch n)))*
        ZaR lam g⁻¹=
      if YoungEdge lam.val mu.val then 1 else 0:=by
  have abL (g:Zae (Fin n)):
      ZaR mu (g.viaEmbedding (Zcl (Zch n)))=
        ∑ nu:cO n mu.val,ZaR nu.val g:=by
    rw [← q7,Ss]
    simp only [q7]
  calc
    _=∑ nu:cO n mu.val,(n.factorial:ℂ)⁻¹*
        ∑ g:Zae (Fin n),ZaR nu.val g*
          ZaR lam g⁻¹:=by
      simp_rw [abL,Zct]
      rw [ZbX,ZaM]
    _=∑ nu:cO n mu.val,if nu.val=lam then (1:ℂ) else 0:=by
      apply Zaj rfl
      intro nu hnu
      exact specht_char_inner (u6 n) nu.val lam
    _=_:=by
      by_cases h:YoungEdge lam.val mu.val
      · let nu₀:cO n mu.val:=⟨lam,h⟩
        rw [if_pos h,Zbw nu₀]
        · simp [nu₀]
        · intro nu hnu hne
          have hval:nu.val ≠ lam:=fun he=> hne (ZaC he)
          simp [hval]
        · simp
      · rw [if_neg h]
        apply ZcW
        intro nu hnu
        have hval:nu.val ≠ lam:=by
          intro he
          exact h (he ▸ nu.property)
        simp [hval]
lemma VW {n:ℕ} (g:Zae (Fin n)):
    (∑ mu:Shape (n+1),(spechtDim mu:ℂ)/((n+1).factorial:ℂ)*
      ZaR mu (g.viaEmbedding (Zcl (Zch n))))=
      if g=1 then 1 else 0:=by
  have h:=Ag (g.viaEmbedding (Zcl (Zch n)))⁻¹
  simpa only [inv_inv,inv_eq_one,SW] using h
lemma TV {n:ℕ} (lam:Shape n):
    (∑ mu:Shape (n+1),if YoungEdge lam.val mu.val then spechtDim mu else 0)=
      (n+1)*spechtDim lam:=by
  have aeg:(∑ mu:Shape (n+1),(spechtDim mu:ℂ)/((n+1).factorial:ℂ)*
      (if YoungEdge lam.val mu.val then 1 else 0))=
      (n.factorial:ℂ)⁻¹*(spechtDim lam:ℂ):=by
    calc
      _=∑ mu:Shape (n+1),(spechtDim mu:ℂ)/((n+1).factorial:ℂ)*
          ((n.factorial:ℂ)⁻¹*∑ g:Zae (Fin n),
            ZaR mu (g.viaEmbedding (Zcl (Zch n)))*
              ZaR lam g⁻¹):=by
        simp only [SK]
      _=(n.factorial:ℂ)⁻¹*∑ g:Zae (Fin n),
          (∑ mu:Shape (n+1),(spechtDim mu:ℂ)/((n+1).factorial:ℂ)*
            ZaR mu (g.viaEmbedding (Zcl (Zch n))))*
              ZaR lam g⁻¹:=by
        simp only [ZaM,Zct]
        rw [ZbX]
        apply Zaj rfl
        intro g hg
        apply Zaj rfl
        intro mu hmu
        ring
      _=_:=by
        simp only [VW,ite_mul,one_mul,zero_mul,
          Zcg,Zat,if_true,inv_one]
        rw [specht_char_one (u6 n)]
  let D:ℂ:=∑ mu:Shape (n+1),if YoungEdge lam.val mu.val then (spechtDim mu:ℂ) else 0
  have hquot:D/((n+1).factorial:ℂ)=(spechtDim lam:ℂ)/(n.factorial:ℂ):=by
    dsimp only [D]
    rw [Zeb]
    convert aeg using 1
    · apply Zaj rfl
      intro mu hmu
      split_ifs <;> simp
    · ring
  have hN:(n.factorial:ℂ) ≠ 0:=Nat.cast_ne_zero.mpr (ZdZ n)
  have hF:((n+1).factorial:ℂ) ≠ 0:=Nat.cast_ne_zero.mpr (ZdZ (n+1))
  have hcross:=(div_eq_div_iff hF hN).mp hquot
  have hD:D=(n+1:ℕ)*(spechtDim lam:ℂ):=by
    apply mul_right_cancel₀ hN
    rw [hcross,Zfn,Zdn]
    ring
  dsimp only [D] at hD
  exact_mod_cast hD
end
section
open QAlgorithms.Papers.Independent.Renew46.P26
lemma Bi {n:ℕ} (lam:Shape n) (mu:Shape (n+1)):
    (cB lam.val:ℚ)/(cB mu.val:ℚ)=
      (spechtDim mu:ℚ)/((n+1:ℕ)*(spechtDim lam:ℚ)):=by
  have hL:(cB lam.val:ℚ) ≠ 0:=Nat.cast_ne_zero.mpr (ZdO (BC _))
  have hM:(cB mu.val:ℚ) ≠ 0:=Nat.cast_ne_zero.mpr (ZdO (BC _))
  have hF:(n.factorial:ℚ) ≠ 0:=Nat.cast_ne_zero.mpr (ZdZ n)
  rw [CA,CA,hookProduct_eq_natural,
    hookProduct_eq_natural,Zfn,Zdn]
  field_simp
lemma J2 {n:ℕ} (lam:Shape n):
    (∑ mu:jg n lam,spechtDim mu.val)=(n+1)*spechtDim lam:=by
  have h:=ZeG (F:=(inferInstance:Fintype (jg n lam))) (p:=fun mu:Shape (n+1)=> YoungEdge lam.val mu.val) (Finset.univ.filter (fun mu:Shape (n+1)=> YoungEdge lam.val mu.val))
    (by intro mu;simp) (fun mu=> spechtDim mu)
  rw [← h,Zfo]
  exact TV lam
lemma Iw {n:ℕ} (lam:Shape n):
    (∑ mu:jg n lam,(cB lam.val:ℚ)/(cB mu.val:ℚ))=1:=by
  simp only [Bi,← Zeb]
  rw [← Nat.cast_sum,J2,Zdn,div_self]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    (Nat.cast_ne_zero.mpr (ZdO (qA lam)))
end
section
open QAlgorithms.Papers.Independent.Renew46.P26
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma Q2 {n:ℕ} (lam:YoungDiagram) (c:HookGrid n)
    (hc:YoungCanInsert lam (c.1.val,c.2.val)):
    nY c (diagramHookGrid n lam)=diagramHookGrid n (u0 lam (c.1.val,c.2.val) hc):=by
  funext d
  by_cases hd:d=c
  · subst d
    simp [nY,diagramHookGrid,u0]
  · have hn:(d.1.val,d.2.val) ≠ (c.1.val,c.2.val):=by
      intro he
      exact hd (ZaA (Zak (congrArg ZaU he)) (Zak (congrArg Zbb he)))
    simp [nY,Zax hd,diagramHookGrid,u0,hn]
end
section
open BooleanPrograms
open QAlgorithms.Papers.Independent.Renew46.P26
lemma Dw {n:ℕ} (lam:Shape n) (c:cV lam):
    af (i3 (diagramHookGrid (n+1) lam.val) (finProdFinEquiv c.val))=
      cB (a8 lam c).val:=by
  change af (qk
    (nY (finProdFinEquiv.symm (finProdFinEquiv c.val)) (diagramHookGrid (n+1) lam.val)))=_
  rw [Zah]
  let hc:=(t4 lam.val c.val).mp c.property
  rw [Q2 lam.val c.val hc,E9]
  apply Tn
  exact (a8 lam c).property.1.le
lemma L7 {n:ℕ} (lam:Shape n):
    (∑ i:Fin ((n+1)*(n+1)),if mQ (diagramHookGrid (n+1) lam.val) i then
      (cB lam.val:ℚ)/
        (af (i3 (diagramHookGrid (n+1) lam.val) i):ℚ) else 0)=1:=by
  let x:=diagramHookGrid (n+1) lam.val
  rw [← (finProdFinEquiv:HookGrid (n+1) ≃ Fin ((n+1)*(n+1))).sum_comp]
  simp only [mQ,Zah]
  have hsub:(∑ c:HookGrid (n+1),if su c x then
      (cB lam.val:ℚ)/(af (i3 x (finProdFinEquiv c)):ℚ) else 0)=
      ∑ c:cV lam,(cB lam.val:ℚ)/
        (af (i3 x (finProdFinEquiv c.val)):ℚ):=by
    rw [← Zfo]
    exact ZeG (F:=(inferInstance:Fintype (cV lam))) _ (by intro c;simp only [ZdF,Zat,true_and];rfl) _
  rw [hsub]
  calc
    _=∑ c:cV lam,(cB lam.val:ℚ)/
        (cB (a8 lam c).val:ℚ):=by
      apply Zaj rfl
      intro c hc
      rw [Dw]
    _=∑ mu:jg n lam,(cB lam.val:ℚ)/(cB mu.val.val:ℚ):=
      (addableGridEquivSuccessor lam).sum_comp (fun mu:jg n lam=>
        (cB lam.val:ℚ)/(cB mu.val.val:ℚ))
    _=1:=Iw lam
lemma yH {n:ℕ} (lam:Shape n):
    0 < ∑ i,dH (diagramHookGrid (n+1) lam.val) i ∧
      ∀ i,(dH (diagramHookGrid (n+1) lam.val) i:ℚ)/
        ((∑ j,dH (diagramHookGrid (n+1) lam.val) j:ℕ):ℚ)=
        if mQ (diagramHookGrid (n+1) lam.val) i then
          (cB lam.val:ℚ)/
            (af (i3 (diagramHookGrid (n+1) lam.val) i):ℚ) else 0:=
  commonDenominatorWeight_normalization _ _ _
    (Cw _) (BC _) (L7 lam)
lemma By {n:ℕ} (lam:Shape n) (c:cV lam):
    (dH (diagramHookGrid (n+1) lam.val) (finProdFinEquiv c.val):ℚ)/
      ((∑ j,dH (diagramHookGrid (n+1) lam.val) j:ℕ):ℚ)=
      (spechtDim (a8 lam c):ℚ)/((n+1:ℕ)*(spechtDim lam:ℚ)):=by
  have h:=(yH lam).2 (finProdFinEquiv c.val)
  have hm:mQ (diagramHookGrid (n+1) lam.val) (finProdFinEquiv c.val)=true:=by
    simpa only [mQ,Zah] using c.property
  rw [if_pos hm,Dw,Bi] at h
  exact h
end
section
open Matrix
open scoped Matrix ComplexConjugate
end
section
open Matrix
open scoped Matrix ComplexConjugate
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma Sx (N:ℕ) (hN:0 < N):
    aM N ⟨0,hN⟩=(fun _=> false):=by
  funext j
  simp [aM]
lemma C7 (N:ℕ) (hN:0 < N) (w:Fin N → ℕ)
    (hw:0 < ∑ i,w i):
    (kP N hN w:Op (Bits (qubits N+1)))*ᵥbasisColumn (fun _=> false)=
      aa (aM N)*ᵥnaturalWeightState w:=by
  have hi:=unitaryExtension_intertwines (aa (aM N))
    (a6 _) (jC (⟨0,hN⟩:Fin N) w)
  rw [← Sx N hN,← inclusionMatrix_mulVec_basisColumn (aM N) ⟨0,hN⟩,
    Zap]
  change (bh (aa (aM N))
    (jC ⟨0,hN⟩ w)*aa (aM N))*ᵥbasisColumn ⟨0,hN⟩=_
  rw [hi,← Zap,IV _ _ hw]
lemma encodedNaturalPreparationUnitary_sum (N:ℕ) (hN:0 < N) (w:Fin N → ℕ)
    (hw:0 < ∑ i,w i):
    (kP N hN w:Op (Bits (qubits N+1)))*ᵥbasisColumn (fun _=> false)=
      ∑ i:Fin N,(dk w i) • ak (aM N i):=by
  rw [C7 N hN w hw]
  conv_lhs=> rw [← VL (dk w)]
  rw [Zbs]
  simp only [Zba,inclusionMatrix_mulVec_basisColumn]
end
section
open Matrix
open scoped Matrix ComplexConjugate
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma successorWeightState_valid {n:ℕ} (lam:Shape n) (c:cV lam):
    dk (dH (diagramHookGrid (n+1) lam.val)) (finProdFinEquiv c.val)=
      (Zac ((spechtDim (a8 lam c):ℝ)/((n+1:ℕ)*(spechtDim lam:ℝ))):ℂ):=by
  have h:=By lam c
  have hR:(dH (diagramHookGrid (n+1) lam.val) (finProdFinEquiv c.val):ℝ)/
      ((∑ j,dH (diagramHookGrid (n+1) lam.val) j:ℕ):ℝ)=
      (spechtDim (a8 lam c):ℝ)/((n+1:ℕ)*(spechtDim lam:ℝ)):=by
    have he:=congrArg (fun x:ℚ=> (x:ℝ)) h
    push_cast at he
    simpa only [Nat.cast_sum,Zcw,Zcx] using he
  unfold dk
  rw [hR]
lemma Ix {n:ℕ} (lam:Shape n) (c:HookGrid (n+1))
    (hc:¬su c (diagramHookGrid (n+1) lam.val)=true):
    dk (dH (diagramHookGrid (n+1) lam.val)) (finProdFinEquiv c)=0:=by
  have hm:¬mQ (diagramHookGrid (n+1) lam.val) (finProdFinEquiv c)=true:=by
    simpa only [mQ,Zah] using hc
  simp [dk,dH,dr,hm]
lemma B8 {n:ℕ} (lam:Shape n):
    (pH (n+1) (by omega) (diagramHookGrid (n+1) lam.val):
      Op (Bits (qubits ((n+1)*(n+1))+1)))*ᵥbasisColumn (fun _=> false)=
      ∑ c:cV lam,
        (Zac ((spechtDim (a8 lam c):ℝ)/((n+1:ℕ)*(spechtDim lam:ℝ))):ℂ) •
          ak (aM ((n+1)*(n+1)) (finProdFinEquiv c.val)):=by
  let w:=dH (diagramHookGrid (n+1) lam.val)
  rw [show pH (n+1) (by omega) (diagramHookGrid (n+1) lam.val)=
    kP ((n+1)*(n+1)) (by positivity) w from rfl,
    encodedNaturalPreparationUnitary_sum _ _ _ (yH lam).1]
  let f:HookGrid (n+1) → Bits (qubits ((n+1)*(n+1))+1) → ℂ:=fun c=>
    dk w (finProdFinEquiv c) •
      ak (aM ((n+1)*(n+1)) (finProdFinEquiv c))
  have he:(∑ i:Fin ((n+1)*(n+1)),dk w i •
      ak (aM ((n+1)*(n+1)) i))=∑ c:HookGrid (n+1),f c:=
    (finProdFinEquiv:HookGrid (n+1) ≃ _).sum_comp _ |>.symm
  rw [he]
  let S:=Finset.univ.filter (fun c:HookGrid (n+1)=> su c (diagramHookGrid (n+1) lam.val)=true)
  have hs:∑ c ∈ S,f c=∑ c:HookGrid (n+1),f c:=by
    apply Zfp (Finset.filter_subset _ _)
    intro c hc hnot
    have hn:¬su c (diagramHookGrid (n+1) lam.val)=true:=by simpa only [S,ZdF,Zat,true_and] using hnot
    change dk (dH (diagramHookGrid (n+1) lam.val)) (finProdFinEquiv c) • _=0
    rw [Ix lam c hn,zero_smul]
  rw [← hs]
  have hsub:=ZeG (F:=(inferInstance:Fintype (cV lam))) S
    (by intro c;simp only [S,ZdF,Zat,true_and]) f
  rw [hsub]
  apply Zaj rfl
  intro c hc
  rw [show f c.val=dk w (finProdFinEquiv c.val) •
    ak (aM ((n+1)*(n+1)) (finProdFinEquiv c.val)) from rfl,
    successorWeightState_valid lam c]
end
section
namespace BooleanPrograms
attribute [-simp] bool_false bool_true
end BooleanPrograms
end
section
open BooleanPrograms
end
section
open BooleanPrograms
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
end
section
open Matrix
open scoped Matrix ComplexConjugate
lemma wP {a b:ℕ} (U:Bits a → Zab (Bits b) ℂ)
    (x y:Bits (a+b)):
    (a3 U:Op (Bits (a+b))) x y=
      if (fun i:Fin a=> x (i.castAdd b))=(fun i:Fin a=> y (i.castAdd b)) then
        (U (fun i=> x (i.castAdd b)):Op (Bits b)) (fun j=> x (j.natAdd a)) (fun j=> y (j.natAdd a)) else 0:=by
  simp only [a3,K_,ZbZ,ZaY,
    Zfm,Zbi,cn,ZaQ,Equiv.prodComm_apply,Prod.swap,
    blockFamilyUnitary,Matrix.blockDiagonal_apply]
lemma xD {a b:ℕ}
    (U:Bits a → Zab (Bits b) ℂ) (z:Bits a):
    ((a3 U:Matrix (Bits (a+b)) (Bits (a+b)) ℂ)*
      aa (ag z):Matrix (Bits (a+b)) (Bits b) ℂ)=
      (aa (ag z)*(U z:Matrix (Bits b) (Bits b) ℂ):
        Matrix (Bits (a+b)) (Bits b) ℂ):=by
  ext x y
  change (∑ w:Bits (a+b),(a3 U:Op (Bits (a+b))) x w*
      aa (ag z) w y)=
    ∑ w:Bits b,aa (ag z) x w*(U z:Op (Bits b)) w y
  simp only [aa]
  simp only [mul_ite,mul_one,mul_zero,Zcg,Zat,if_true]
  rw [wP,b4,b3]
  have he (w:Bits b):x=ag z w ↔
      (fun i=> x (i.castAdd b))=z ∧ (fun j=> x (j.natAdd a))=w:=by
    rw [← (cn a b).injective.eq_iff]
    simp only [ag,Zas,Zbu]
    simp only [cn,ZaQ,ZbM]
  simp only [he,ite_mul,one_mul,zero_mul]
  by_cases hx:(fun i:Fin a=> x (i.castAdd b))=z
  · simp only [hx,and_true,if_true,true_and]
    simp
  · simp only [hx,false_and,if_false,Zbh]
open Matrix
open scoped Matrix ComplexConjugate
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
end
section
set_option maxHeartbeats 1000000
open Matrix
open scoped Matrix ComplexConjugate
end
section
open Matrix
open scoped Matrix ComplexConjugate
end
section
open QAlgorithms Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise ENNReal
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
end
section
open QAlgorithms
open scoped BigOperators
namespace BooleanPrograms
attribute [-simp] bool_false bool_true
end BooleanPrograms
end
section
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
end
section
open QAlgorithms Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
open BooleanPrograms
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
end
section
end
section
open Matrix
open scoped Matrix ComplexConjugate
end
section
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
end
section
set_option maxHeartbeats 1000000
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
open BooleanPrograms
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise ENNReal
end
section
set_option maxHeartbeats 1000000
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
open BooleanPrograms
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise ENNReal
open BooleanPrograms
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
lemma de {a:Type} [Fintype a] [DecidableEq a]
    (p:a ≃ a) (x:a):(ah p:Op a)*ᵥbasisColumn x=ak (p x):=by
  rw [matrix_mulVec_basisColumn]
  funext y
  simp only [eo,ak]
lemma w6 {v w:ℕ} {t:Type} [Fintype t]
    (e:Fin v ↪ Fin w) (env:aS e → Bool) (U:Op (Bits v)) (x:Bits v)
    (c:t → ℂ) (y:t → Bits v)
    (h:U*ᵥbasisColumn x=∑ j,c j • ak (y j)):
    aP e U*ᵥbasisColumn (aJ e env x)=
      ∑ j,c j • ak (aJ e env (y j)):=by
  rw [← inclusionMatrix_mulVec_basisColumn (aJ e env) x,Zap,
    liftWireMatrix_attach_intertwines,← Zap,h,Zbs]
  simp only [Zba,inclusionMatrix_mulVec_basisColumn]
end
section
open Matrix
open scoped Matrix ComplexConjugate
open BooleanPrograms
lemma wV {a b:ℕ} {t:Type} [Fintype t]
    (U:Bits a → Zab (Bits b) ℂ) (z:Bits a) (x:Bits b)
    (coeff:t → ℂ) (y:t → Bits b)
    (h:(U z:Op (Bits b))*ᵥbasisColumn x=∑ j,coeff j • ak (y j)):
    (a3 U:Op (Bits (a+b)))*ᵥbasisColumn (ag z x)=
      ∑ j,coeff j • ak (ag z (y j)):=by
  have he:((a3 U:Op (Bits (a+b)))*aa (ag z):
      Matrix (Bits (a+b)) (Bits b) ℂ)=
      (aa (ag z)*(U z:Op (Bits b)):Matrix (Bits (a+b)) (Bits b) ℂ):=by
    convert xD U z using 1 <;> ext i j <;> rfl
  rw [← inclusionMatrix_mulVec_basisColumn (ag z) x,Zap]
  calc
    _=(aa (ag z)*(U z:Op (Bits b)))*ᵥbasisColumn x:=
      congrArg (fun M:Matrix (Bits (a+b)) (Bits b) ℂ=> M*ᵥbasisColumn x) he
    _=aa (ag z)*ᵥ((U z:Op (Bits b))*ᵥbasisColumn x):=
      (Zap _ _ _).symm
    _=_:=by
      rw [h,Zbs]
      simp only [Zba,inclusionMatrix_mulVec_basisColumn]
lemma DX {n:ℕ} (lam:Shape n):
    (g1 (n+1) (by omega):Op (Bits (ct (n+1))))*ᵥ
      ak (ag (al (diagramHookGrid (n+1) lam.val)) (fun _=> false))=
      ∑ c:cV lam,
        (Zac ((spechtDim (a8 lam c):ℝ)/((n+1:ℕ)*(spechtDim lam:ℝ))):ℂ) •
          ak (ag (al (diagramHookGrid (n+1) lam.val))
            (aM ((n+1)*(n+1)) (finProdFinEquiv c.val))):=by
  apply wV
  change (pH (n+1) (by omega)
    (jJ (al (diagramHookGrid (n+1) lam.val))):Op (Bits (qubits ((n+1)*(n+1))+1)))*ᵥbasisColumn _=_
  rw [p_]
  exact B8 lam
lemma Vf {n:ℕ} (x:HookGrid n → Bool) (c:HookGrid n):
    al (nY c x)=Zag (al x) (finProdFinEquiv c) true:=by
  funext j
  by_cases hj:j=finProdFinEquiv c
  · subst j
    simp only [al,nY,Zah,ZaK]
  · have hc:finProdFinEquiv.symm j≠c:=fun he=> hj (finProdFinEquiv.symm_apply_eq.mp he)
    simp only [al,nY,Zax hc,Zax hj]
lemma Qz {n:ℕ} (lam:Shape n) (c:cV lam):
    al (diagramHookGrid (n+1) lam.val) (finProdFinEquiv c.val)=false:=by
  have h:=c.property
  simp only [su,Bool.and_eq_true,Bool.not_eq_true'] at h
  simpa only [al,Zah] using h.1.1
end
section
lemma UK {a b c d:ℕ} {x y:FourRegisterWord a b c d}
    (hA:∀ i,x (sZ a b c d i)=y (sZ a b c d i))
    (hB:∀ i,x (q3 a b c d i)=y (q3 a b c d i))
    (hC:∀ i,x (t6 a b c d i)=y (t6 a b c d i))
    (hD:∀ i,x (t5 a b c d i)=y (t5 a b c d i)):x=y:=by
  funext i
  obtain ⟨j,rfl⟩:=(tc a b c d).surjective i
  rcases j with (i|i)|(i|i)
  · exact hA i
  · exact hB i
  · exact hC i
  · exact hD i
@[simp] lemma Ly {a b c d:ℕ} (i:Fin b):
    f0 a b c d (i.castAdd c)=q3 a b c d i:=by
  simp [f0,ve,q3]
@[simp] lemma JF {a b c d:ℕ} (i:Fin c):
    f0 a b c d (i.natAdd b)=t6 a b c d i:=by
  simp [f0,ve,t6]
@[simp] lemma DO {a b c d:ℕ} (i:Fin b):
    dS a b c d (i.castAdd d)=q3 a b c d i:=by
  simp [dS,tP,q3]
@[simp] lemma C4 {a b c d:ℕ} (i:Fin d):
    dS a b c d (i.natAdd b)=t5 a b c d i:=by
  simp [dS,tP,t5]
lemma YT {a b c d:ℕ} (A:Bits a) (B:Bits b) (C:Bits c) (D:Bits d):
    (fun j=> eN A B C D (f0 a b c d j))=ag B C:=by
  apply (cn b c).injective
  apply ZaA
  · change (fun i:Fin b=> eN A B C D (f0 a b c d (i.castAdd c)))=_
    simp only [Ly,vq]
    exact (b4 B C).symm
  · change (fun i:Fin c=> eN A B C D (f0 a b c d (i.natAdd b)))=_
    simp only [JF,rT]
    exact (b3 B C).symm
lemma SY {a b c d:ℕ} (A:Bits a) (B:Bits b) (C:Bits c) (D:Bits d):
    (fun j=> eN A B C D (dS a b c d j))=ag B D:=by
  apply (cn b d).injective
  apply ZaA
  · change (fun i:Fin b=> eN A B C D (dS a b c d (i.castAdd d)))=_
    simp only [DO,vq]
    exact (b4 B D).symm
  · change (fun i:Fin d=> eN A B C D (dS a b c d (i.natAdd b)))=_
    simp only [C4,rS]
    exact (b3 B D).symm
end
section
lemma SZ {a b c d:ℕ} (A:Bits a) (B B':Bits b) (C C':Bits c) (D:Bits d):
    (fun t:aS (f0 a b c d)=> eN A B C D t.val)=
      (fun t:aS (f0 a b c d)=> eN A B' C' D t.val):=by
  funext t
  obtain ⟨j,hj⟩:=(tc a b c d).surjective t.val
  rcases j with (i|i)|(i|i)
  · rw [← hj]
    exact (rU A B C D i).trans (rU A B' C' D i).symm
  · exact Zcb (t.property (i.castAdd c) ((Ly i).trans hj))
  · exact Zcb (t.property (i.natAdd b) ((JF i).trans hj))
  · rw [← hj]
    exact (rS A B C D i).trans (rS A B' C' D i).symm
lemma Mq {a b c d:ℕ} (A:Bits a) (B B':Bits b) (C:Bits c) (D D':Bits d):
    (fun t:aS (dS a b c d)=> eN A B C D t.val)=
      (fun t:aS (dS a b c d)=> eN A B' C D' t.val):=by
  funext t
  obtain ⟨j,hj⟩:=(tc a b c d).surjective t.val
  rcases j with (i|i)|(i|i)
  · rw [← hj]
    exact (rU A B C D i).trans (rU A B' C D' i).symm
  · exact Zcb (t.property (i.castAdd d) ((DO i).trans hj))
  · rw [← hj]
    exact (rT A B C D i).trans (rT A B' C D' i).symm
  · exact Zcb (t.property (i.natAdd b) ((C4 i).trans hj))
lemma V9 {a b c d:ℕ} (p:Bits (b+c) ≃ Bits (b+c))
    (A:Bits a) (B B':Bits b) (C C':Bits c) (D:Bits d)
    (hp:p (ag B C)=ag B' C'):
    fT (f0 a b c d) p (eN A B C D)=eN A B' C' D:=by
  apply (aU (f0 a b c d)).injective
  rw [gN]
  apply ZaA
  · change p (fun j=> eN A B C D (f0 a b c d j))=
      (fun j=> eN A B' C' D (f0 a b c d j))
    rw [YT,YT,hp]
  · exact SZ A B B' C C' D
lemma Qk {a b c d:ℕ} (p:Bits (b+d) ≃ Bits (b+d))
    (A:Bits a) (B B':Bits b) (C:Bits c) (D D':Bits d)
    (hp:p (ag B D)=ag B' D'):
    fT (dS a b c d) p (eN A B C D)=eN A B' C D':=by
  apply (aU (dS a b c d)).injective
  rw [gN]
  apply ZaA
  · change p (fun j=> eN A B C D (dS a b c d j))=
      (fun j=> eN A B' C D' (dS a b c d j))
    rw [SY,SY,hp]
  · exact Mq A B B' C D D'
end
section
open Matrix
open scoped Matrix ComplexConjugate
lemma Q4 {a b c d:ℕ} (i:Fin a):sZ a b c d i=(i.castAdd b).castAdd (c+d):=rfl
lemma Q3 {a b c d:ℕ} (i:Fin b):q3 a b c d i=(i.natAdd a).castAdd (c+d):=rfl
lemma Yh {a b c d:ℕ} (i:Fin c):t6 a b c d i=(i.castAdd d).natAdd (a+b):=rfl
lemma Yg {a b c d:ℕ} (i:Fin d):t5 a b c d i=(i.natAdd c).natAdd (a+b):=rfl
lemma Zh {a b c d:ℕ} (A:Bits a) (B:Bits b) (C:Bits c) (D:Bits d):
    eN A B C D=ag (ag A B) (ag C D):=by
  apply UK
  · intro i
    rw [rU,Q4]
    exact ((congrFun (b4 (ag A B) (ag C D)) (i.castAdd b)).trans
      (congrFun (b4 A B) i)).symm
  · intro i
    rw [vq,Q3]
    exact ((congrFun (b4 (ag A B) (ag C D)) (i.natAdd a)).trans
      (congrFun (b3 A B) i)).symm
  · intro i
    rw [rT,Yh]
    exact ((congrFun (b3 (ag A B) (ag C D)) (i.castAdd d)).trans
      (congrFun (b4 C D) i)).symm
  · intro i
    rw [rS,Yg]
    exact ((congrFun (b3 (ag A B) (ag C D)) (i.natAdd c)).trans
      (congrFun (b3 C D) i)).symm
lemma ZQ {a b c d:ℕ} (A:Bits a) (B:Bits b) (C:Bits c) (D:Bits d):
    (fun j=> eN A B C D (jP a b c d j))=ag A B:=by
  rw [Zh]
  exact b4 _ _
lemma RG {a b c d:ℕ} (A A':Bits a) (B B':Bits b) (C:Bits c) (D:Bits d):
    (fun t:aS (jP a b c d)=> eN A B C D t.val)=
      (fun t:aS (jP a b c d)=> eN A' B' C D t.val):=by
  funext t
  obtain ⟨j,hj⟩:=(tc a b c d).surjective t.val
  rcases j with (i|i)|(i|i)
  · exact Zcb (t.property (i.castAdd b) (Q4 i |>.symm.trans hj))
  · exact Zcb (t.property (i.natAdd a) (Q3 i |>.symm.trans hj))
  · rw [← hj]
    exact (rT A B C D i).trans (rT A' B' C D i).symm
  · rw [← hj]
    exact (rS A B C D i).trans (rS A' B' C D i).symm
lemma An {a b c d:ℕ} {t:Type} [Fintype t]
    (U:Op (Bits (a+b))) (A:Bits a) (B:Bits b) (C:Bits c) (D:Bits d)
    (coeff:t → ℂ) (A':t → Bits a) (B':t → Bits b)
    (h:U*ᵥbasisColumn (ag A B)=
      ∑ j,coeff j • ak (ag (A' j) (B' j))):
    aP (jP a b c d) U*ᵥbasisColumn (eN A B C D)=
      ∑ j,coeff j • ak (eN (A' j) (B' j) C D):=by
  let e:=jP a b c d
  let env:aS e → Bool:=fun t=> eN A B C D t.val
  have acr (A0:Bits a) (B0:Bits b):aJ e env (ag A0 B0)=eN A0 B0 C D:=by
    apply (aU e).injective
    rw [aR]
    apply ZaA
    · exact (ZQ A0 B0 C D).symm
    · exact RG A A0 B B0 C D
  rw [← acr A B]
  have he:=w6 e env U (ag A B) coeff
    (fun j=> ag (A' j) (B' j)) h
  simpa only [acr] using he
end
section
namespace BooleanPrograms
attribute [-simp] bool_false bool_true
lemma yd {w q:ℕ} (x:Fin w → Bool) (hx:af x < 2^q):
    af (nk q x)=af x:=by
  exact dL hx
end BooleanPrograms
end
section
set_option maxHeartbeats 1000000
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma y5 {w:ℕ} (B:ℕ) (hB:0 < B) (hBw:B < 2^w) (x:(Fin w → Bool)):
    af (iH B x)=af x/B:=by
  have h:=WordOp.xj .divide x (au w B) (by
    change 0 < af (au w B)
    rwa [bL hBw])
  change af (iH B x)=(af x/af (au w B)) % 2^w at h
  rw [bL hBw,Zbj ((ZcN _ _).trans_lt (cX x))] at h
  exact h
lemma C_ {w:ℕ} (B:ℕ) (hB:0 < B) (hBw:B < 2^w) (x:(Fin w → Bool)):
    af (jU B x)=(af x/B)*B:=by
  have h:=WordOp.xj .multiply (iH B x) (au w B) trivial
  change af (jU B x)=(af (iH B x)*af (au w B)) % 2^w at h
  rw [y5 B hB hBw,bL hBw,
    Zbj ((Nat.div_mul_le_self _ _).trans_lt (cX x))] at h
  exact h
lemma candidateRemainderWord_value {w:ℕ} (B:ℕ) (hB:0 < B) (hBw:B < 2^w) (x:(Fin w → Bool)):
    af (mM B x)=af x%B:=by
  have hv:af (jU B x) ≤ af x:=by
    rw [C_ B hB hBw]
    exact Nat.div_mul_le_self _ _
  have h:=WordOp.xj .subtract x (jU B x) hv
  change af (mM B x)=(af x-af (jU B x)) % 2^w at h
  rw [C_ B hB hBw,
    Zbj ((ZcC _ _).trans_lt (cX x))] at h
  rw [h]
  have he:af x%B+(af x/B)*B=af x:=by
    simpa only [Zbn] using Zes (af x) B
  omega
end
section
set_option maxHeartbeats 1000000
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma Si {w q B:ℕ} (hB:B < 2^w) (y:Fin (q+q) → Bool)
    (hr:af (fun j:Fin q=> y (j.castAdd q)) < 2^w)
    (hc:af (fun j:Fin q=> y (j.natAdd q)) < 2^w)
    (ht:af (fun j:Fin q=> y (j.castAdd q))*B+
      af (fun j:Fin q=> y (j.natAdd q)) < 2^w):
    af (my w B y)=
      af (fun j:Fin q=> y (j.castAdd q))*B+
        af (fun j:Fin q=> y (j.natAdd q)):=by
  let r:=nk w (fun j:Fin q=> y (j.castAdd q))
  let c:=nk w (fun j:Fin q=> y (j.natAdd q))
  have hm:=WordOp.xj .multiply r (au w B) trivial
  have hr':af r=af (fun j:Fin q=> y (j.castAdd q)):=yd _ hr
  have hc':af c=af (fun j:Fin q=> y (j.natAdd q)):=yd _ hc
  change af (WordOp.multiply.wordValue r (au w B))=(af r*af (au w B))%2^w at hm
  rw [hr',bL hB,Zbj (by omega)] at hm
  have ha:=WordOp.xj .add (WordOp.multiply.wordValue r (au w B)) c trivial
  change af (my w B y)=(af (WordOp.multiply.wordValue r (au w B))+af c)%2^w at ha
  rw [hm,hc',Zbj ht] at ha
  exact ha
lemma DQ {w q B:ℕ} (hB:0 < B) (hBw:B < 2^w) (hBq:B < 2^q)
    (x:Fin w → Bool) (hx:af x < B*B):
    af (fun j:Fin q=> dK q B x (j.castAdd q))=af x/B ∧
      af (fun j:Fin q=> dK q B x (j.natAdd q))=af x%B:=by
  have hr:af x/B < B:=(Nat.div_lt_iff_lt_mul hB).mpr hx
  have hc:af x%B < B:=Zdy _ hB
  have hr':af (iH B x) < 2^q:=by
    rw [y5 B hB hBw]
    exact hr.trans hBq
  have hc':af (mM B x) < 2^q:=by
    rw [candidateRemainderWord_value B hB hBw]
    exact hc.trans hBq
  simp only [dK,ZaS,ZaT]
  rw [yd _ hr',yd _ hc',y5 B hB hBw,
    candidateRemainderWord_value B hB hBw]
  exact ⟨rfl,rfl⟩
lemma Wz {w q B:ℕ} (hB:0 < B) (hBw:B < 2^w) (hBq:B < 2^q)
    (x:Fin w → Bool) (hx:af x < B*B):
    my w B (dK q B x)=x:=by
  have ⟨hr,hc⟩:=DQ hB hBw hBq x hx
  have hrB:af x/B < B:=(Nat.div_lt_iff_lt_mul hB).mpr hx
  have hcB:af x%B < B:=Zdy _ hB
  have he:(af x/B)*B+af x%B=af x:=by
    simpa only [Zbn,ZcM] using Zes (af x) B
  apply jV w
  rw [Si hBw _ (by rw [hr];exact hrB.trans hBw)
    (by rw [hc];exact hcB.trans hBw) (by rw [hr,hc,he];exact cX x),hr,hc,he]
end
section
open QAlgorithms
end
section
open QAlgorithms
end
section
open QAlgorithms Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
end
section
open Matrix
open scoped Matrix ComplexConjugate
lemma zQ {a b:Type} [Fintype a] [DecidableEq a]
    (A:Matrix b a ℂ) (p:a ≃ a):A*(ah p:Op a)=A.submatrix id p:=by
  ext x y
  simp [Zav,eo,mul_ite]
end
section
set_option maxHeartbeats 1000000
end
section
set_option maxHeartbeats 1000000
open Matrix
open scoped Matrix ComplexConjugate
open BooleanPrograms
end
section
set_option maxHeartbeats 1000000
open Matrix
open scoped Matrix ComplexConjugate
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
end
section
set_option maxHeartbeats 1000000
open Matrix
open scoped Matrix ComplexConjugate
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma Q_ {a b:ℕ} (f:Bits b → Bits a) (z:Bits a) (x:Bits b):
    va f (ag z x)=
      ag (fun i=> ZaG (f x i) (z i)) x:=by
  apply (cn a b).injective
  apply ZaA
  · funext i
    change sW f (ag z x) (i.castAdd b)=
      ag (fun i=> ZaG (f x i) (z i)) x (i.castAdd b)
    rw [xorFirstWord_prefix,b3,congrFun (b4 z x) i,
      congrFun (b4 (fun i=> ZaG (f x i) (z i)) x) i]
  · change (fun j:Fin b=> sW f (ag z x) (j.natAdd a))=
      (fun j:Fin b=> ag (fun i=> ZaG (f x i) (z i)) x (j.natAdd a))
    rw [xorFirstWord_suffix,b3,b3]
end
section
open Matrix
open scoped Matrix ComplexConjugate
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma QV {N w:ℕ} (e:Fin N ↪ Bits w) (c j:Fin N):
    mn e (e c) j=decide (c=j):=by
  apply Bool.eq_iff_iff.mpr
  simp only [mn,kR,decide_eq_true_eq,e.injective.eq_iff]
lemma V5 {N w:ℕ} (e:Fin N ↪ Bits w) (c:Fin N) (x:Bits N)
    (hx:x c=false):
    (fun j=> ZaG (mn e (e c) j) (x j))=Zag x c true:=by
  funext j
  rw [QV]
  by_cases hj:j=c
  · subst j
    simp only [decide_true,hx,ZaK]
    rfl
  · have hcj:c≠j:=Zbg hj
    simp only [hcj,decide_false,ZbO,Zax hj]
lemma Ds {a b:ℕ} (f:Bits a → Bits b) (z:Bits a) (x:Bits b):
    lP f (ag z x)=
      ag z (fun j=> ZaG (f z j) (x j)):=by
  apply (cn a b).injective
  apply ZaA
  · change (fun i:Fin a=> qv f (ag z x) (i.castAdd b))=
      (fun i:Fin a=> ag z (fun j=> ZaG (f z j) (x j)) (i.castAdd b))
    rw [xorTargetWord_prefix,b4,b4]
  · funext j
    change qv f (ag z x) (j.natAdd a)=
      ag z (fun j=> ZaG (f z j) (x j)) (j.natAdd a)
    rw [xorTargetWord_suffix,b4,congrFun (b3 z x) j,
      congrFun (b3 z (fun j=> ZaG (f z j) (x j))) j]
lemma XA {N w:ℕ} (e:Fin N ↪ Bits w) (c:Fin N) (x:Bits N)
    (hx:x c=false):
    lP (mn e) (ag (e c) x)=
      ag (e c) (Zag x c true):=by
  rw [Ds,V5 e c x hx]
end
section
set_option maxHeartbeats 1000000
open Matrix
open scoped Matrix ComplexConjugate
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma FY {w q B:ℕ} (hB:0 < B) (hBw:B < 2^w) (hBq:B < 2^q)
    (x:Bits w) (hx:af x < B*B):
    iw w q B (ag x (fun _:Fin (q+q)=> false))=
      ag (fun _:Fin w=> false) (dK q B x):=by
  change va (@my w q B)
    (lP (@dK w q B) (ag x (fun _=> false)))=_
  rw [Ds]
  have hd:(fun j=> ZaG (dK q B x j) false)=dK q B x:=by
    funext j
    exact ZdV _
  rw [hd,Q_,Wz hB hBw hBq x hx]
  have he:(fun j=> ZaG (x j) (x j))=(fun _:Fin w=> false):=by
    funext j
    cases x j <;> rfl
  rw [he]
end
section
set_option maxHeartbeats 200000
open Matrix
open scoped Matrix ComplexConjugate
open BooleanPrograms
lemma RZ {n:ℕ} (lam:Shape n) (c:cV lam):
    al (diagramHookGrid (n+1) (a8 lam c).val)=
      Zag (al (diagramHookGrid (n+1) lam.val)) (finProdFinEquiv c.val) true:=by
  rw [← Vf,Q2 lam.val c.val ((t4 lam.val c.val).mp c.property)]
  rfl
lemma Ft {n q:ℕ} (lam:Shape n) (c:cV lam)
    (hq:n+1 < 2^q):
    oX (n+1) q
      (eN (al (diagramHookGrid (n+1) lam.val))
        (aM ((n+1)*(n+1)) (finProdFinEquiv c.val))
        (al (diagramHookGrid (n+1) lam.val)) (fun _:Fin (q+q)=> false))=
      eN (al (diagramHookGrid (n+1) lam.val)) (fun _=> false)
        (al (diagramHookGrid (n+1) (a8 lam c).val))
        (dK q (n+1) (aM ((n+1)*(n+1)) (finProdFinEquiv c.val))):=by
  let z:=al (diagramHookGrid (n+1) lam.val)
  let v:=aM ((n+1)*(n+1)) (finProdFinEquiv c.val)
  have hmid:=V9 (a:=(n+1)*(n+1)) (b:=ay (n+1))
    (c:=(n+1)*(n+1)) (d:=q+q) (lP (mn (aM ((n+1)*(n+1)))))
    z v v z (Zag z (finProdFinEquiv c.val) true) (fun _:Fin (q+q)=> false)
    (XA _ _ _ (Qz lam c))
  have hv:af v=(finProdFinEquiv c.val).val:=dL (rL _)
  have htransfer:=FY (by omega:0 < n+1)
    (lT (n+1) (by omega)) hq v (by rw [hv];exact (finProdFinEquiv c.val).isLt)
  have hlast:=Qk (a:=(n+1)*(n+1)) (b:=ay (n+1))
    (c:=(n+1)*(n+1)) (d:=q+q) (iw (ay (n+1)) q (n+1))
    z v (fun _=> false) (Zag z (finProdFinEquiv c.val) true) (fun _:Fin (q+q)=> false)
    (dK q (n+1) v) htransfer
  change oW (n+1) q (pn (n+1) q (eN z v z (fun _=> false)))=_
  dsimp only [oW,pn]
  rw [hmid,hlast,RZ]
lemma JQ {n q:ℕ} (lam:Shape n) (hq:n+1 < 2^q):
    (nS (n+1) q (by omega):Op (Bits (a2 (n+1) q)))*ᵥ
      ak (eN (al (diagramHookGrid (n+1) lam.val)) (fun _=> false)
        (al (diagramHookGrid (n+1) lam.val)) (fun _:Fin (q+q)=> false))=
      ∑ c:cV lam,
        (Zac ((spechtDim (a8 lam c):ℝ)/((n+1:ℕ)*(spechtDim lam:ℝ))):ℂ) •
          ak (eN (al (diagramHookGrid (n+1) lam.val)) (fun _=> false)
            (al (diagramHookGrid (n+1) (a8 lam c).val))
            (dK q (n+1) (aM ((n+1)*(n+1)) (finProdFinEquiv c.val)))):=by
  have h:=An (a:=(n+1)*(n+1)) (b:=ay (n+1))
    (c:=(n+1)*(n+1)) (d:=q+q)
    (g1 (n+1) (by omega):Op (Bits (ct (n+1))))
    (al (diagramHookGrid (n+1) lam.val)) (fun _=> false)
    (al (diagramHookGrid (n+1) lam.val)) (fun _:Fin (q+q)=> false)
    (fun c:cV lam=>
      (Zac ((spechtDim (a8 lam c):ℝ)/((n+1:ℕ)*(spechtDim lam:ℝ))):ℂ))
    (fun _=> al (diagramHookGrid (n+1) lam.val))
    (fun c=> aM ((n+1)*(n+1)) (finProdFinEquiv c.val)) (DX lam)
  change ((ah (oX (n+1) q):Op (Bits (a2 (n+1) q)))*
    aP (jP ((n+1)*(n+1)) (ay (n+1)) ((n+1)*(n+1)) (q+q))
      (g1 (n+1) (by omega):Op (Bits (ct (n+1)))))*ᵥbasisColumn _=_
  rw [← Zap,h,Zbs]
  simp only [Zba,de,Ft lam _ hq]
end
section
namespace NaturalPolynomialBound
variable {ι:Type} {B f g:ι → ℕ}
lemma constant (B:ι → ℕ) (c:ℕ):NaturalPolynomialBound B (fun _=> c):=
  ⟨c,0,by intro x;simp⟩
lemma mono (hf:NaturalPolynomialBound B f) (h:∀ x,g x ≤ f x):NaturalPolynomialBound B g:=by
  obtain ⟨c,K,hf⟩:=hf
  exact ⟨c,K,fun x=> (h x).trans (hf x)⟩
lemma add (hB:∀ x,1 ≤ B x) (hf:NaturalPolynomialBound B f) (hg:NaturalPolynomialBound B g):
    NaturalPolynomialBound B (fun x=> f x+g x):=by
  obtain ⟨c,K,hf⟩:=hf
  obtain ⟨d,L,hg⟩:=hg
  refine ⟨c+d,K+L,?_⟩
  intro x
  have hK:(B x)^K ≤ (B x)^(K+L):=Zbo (hB x) (by omega)
  have hL:(B x)^L ≤ (B x)^(K+L):=Zbo (hB x) (by omega)
  calc
    _ ≤ c*(B x)^K+d*(B x)^L:=Zdv (hf x) (hg x)
    _ ≤ c*(B x)^(K+L)+d*(B x)^(K+L):=by gcongr
    _=_:=by ring
lemma mul (hf:NaturalPolynomialBound B f) (hg:NaturalPolynomialBound B g):
    NaturalPolynomialBound B (fun x=> f x*g x):=by
  obtain ⟨c,K,hf⟩:=hf
  obtain ⟨d,L,hg⟩:=hg
  refine ⟨c*d,K+L,?_⟩
  intro x
  calc
    _ ≤ (c*(B x)^K)*(d*(B x)^L):=Zdf (hf x) (hg x)
    _=_:=by rw [pow_add];ring
lemma pow (hf:NaturalPolynomialBound B f) (K:ℕ):
    NaturalPolynomialBound B (fun x=> (f x)^K):=by
  obtain ⟨c,L,hf⟩:=hf
  refine ⟨c^K,L*K,?_⟩
  intro x
  simpa only [mul_pow,pow_mul] using ZdY (hf x) K
lemma sub (hf:NaturalPolynomialBound B f) (g:ι → ℕ):
    NaturalPolynomialBound B (fun x=> f x-g x):=hf.mono (by intro x;omega)
lemma xE (hf:NaturalPolynomialBound B f):
    NaturalPolynomialBound B (fun x=> ZcS 2 (f x)):=
  hf.mono (fun x=> ZfY (Nat.lt_two_pow_self.le:f x ≤ 2^(f x)))
end NaturalPolynomialBound
end
open NaturalPolynomialBound renaming add → PPA, mul → PPM, pow → PPP, sub → PPS, xE → PPC, constant → PPK
section
set_option maxHeartbeats 200000
open BooleanPrograms

variable {ι:Type} {B q n:ι → ℕ}
end
section
set_option maxHeartbeats 400000
open Matrix
open scoped Matrix ComplexConjugate ENNReal
variable {ι:Type} {B a b A sp sq r n:ι → ℕ}
end
section
set_option maxHeartbeats 400000
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
end
section
set_option maxHeartbeats 400000
open Matrix
open scoped Matrix ComplexConjugate ENNReal
variable {ι:Type} {F B q r:ι → ℕ}
end
section
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma TH {B q:ℕ} (hB:0 < B) (hq:B < 2^q)
    (c:Fin B × Fin B):
    dK q B (aM (B*B) (finProdFinEquiv c))=
      nd q c:=by
  have hv:af (aM (B*B) (finProdFinEquiv c))=
      (finProdFinEquiv c).val:=dL (rL _)
  have h:=DQ hB (lT B hB) hq
    (aM (B*B) (finProdFinEquiv c)) (by rw [hv];exact (finProdFinEquiv c).isLt)
  have hr:(finProdFinEquiv c).val/B=c.1.val:=by
    simp only [finProdFinEquiv_apply_val]
    simpa [ZcM,Zbn,Nat.div_eq_of_lt c.2.isLt] using
      Nat.mul_add_div hB c.1.val c.2.val
  have hc:(finProdFinEquiv c).val%B=c.2.val:=by
    simp [finProdFinEquiv_apply_val,Nat.add_mod,Zbj c.2.isLt]
  rw [hv,hr,hc] at h
  have er:(fun j:Fin q=> dK q B
      (aM (B*B) (finProdFinEquiv c)) (j.castAdd q))=au q c.1.val:=by
    apply jV q
    rw [h.1,bL (c.1.isLt.trans hq)]
  have ec:(fun j:Fin q=> dK q B
      (aM (B*B) (finProdFinEquiv c)) (j.natAdd q))=au q c.2.val:=by
    apply jV q
    rw [h.2,bL (c.2.isLt.trans hq)]
  funext j
  refine Zao (fun i=> ?_) (fun i=> ?_) j
  · simpa only [nd,ZaS] using congrFun er i
  · simpa only [nd,ZaT] using congrFun ec i
end
section
lemma XL {lam nu:YoungDiagram} (h:lam ≤ nu) (i:ℕ):lam.rowLen i ≤ nu.rowLen i:=by
  by_contra hh
  have hm:(i,nu.rowLen i)∈lam:=YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
  have hc:=YoungDiagram.mem_iff_lt_rowLen.mp (h hm)
  exact (lt_irrefl _) hc
lemma OQ (lam:YoungDiagram) (B:ℕ):StrictAnti (bR lam (B:=B)):=by
  intro i j hij
  have hlen:(lam.rowLen j.val:ℝ) ≤ (lam.rowLen i.val:ℝ):=by exact_mod_cast lam.rowLen_anti i.val j.val hij.le
  have ad6:(i.val:ℝ) < (j.val:ℝ):=by exact_mod_cast hij
  dsimp only [bR]
  linarith
lemma VX {lam nu:YoungDiagram} (h:lam ≤ nu) (B:ℕ) (i:Fin B):
    bR lam i ≤ bR nu i:=by
  have hlen:(lam.rowLen i.val:ℝ) ≤ (nu.rowLen i.val:ℝ):=by exact_mod_cast XL h i.val
  dsimp only [bR]
  linarith
lemma Qa {lam nu:YoungDiagram} (h:Zaw lam nu)
    (B:ℕ) (i j:Fin B) (hij:i < j):bR nu j < bR lam i:=by
  have hm:=nu.rowLen_anti (i.val+1) j.val (by exact Zbk hij)
  have hi:=horizontalStrip_row_interlace h i.val
  have hlen:(nu.rowLen j.val:ℝ) ≤ (lam.rowLen i.val:ℝ):=by exact_mod_cast hm.trans hi
  have ad6:(i.val:ℝ) < (j.val:ℝ):=by exact_mod_cast hij
  dsimp only [bR]
  linarith
end
section
open QAlgorithms.Papers.Independent.Renew46.P26
lemma CI {n:ℕ} (T:YoungTableau n) (k:ℕ) (hk:k ≤ n):
    tableauShape (aQ T k hk) ≤ tableauShape T:=by
  intro c hc
  obtain ⟨i,hi,he⟩:=Finset.mem_image.mp hc
  exact Finset.mem_image.mpr ⟨Zaz hk i,Zat _,he⟩
lemma Mm {n:ℕ} (T:YoungTableau n) (k l:ℕ) (hkl:k ≤ l) (hl:l ≤ n):
    tableauShape (aQ T k (hkl.trans hl)) ≤ tableauShape (aQ T l hl):=by
  rw [← EU T l k hl hkl]
  exact CI _ _ _
lemma zi {lam mu nu:YoungDiagram} (h:Zaw lam nu)
    (hlm:lam ≤ mu) (hmn:mu ≤ nu):Zaw lam mu:=by
  refine ⟨hlm,?_⟩
  intro a ha hna b hb hnb hab
  exact h.2 a (hmn ha) hna b (hmn hb) hnb hab
lemma KP {n:ℕ} (T:YoungTableau (n+1)):
    lR T=aQ T n (Zch n):=by
  apply ZaC
  funext i
  rfl
lemma zb {n:ℕ} (T:YoungTableau (n+1)) (k:ℕ) (hk:k ≤ n):
    aQ (lR T) k hk=aQ T k (by omega):=by
  rw [KP,EU]
lemma GF {n:ℕ} (T:YoungTableau n) (k:ℕ) (hk:k ≤ n)
    (i:Fin n) (hi:k ≤ i.val):T.val i∉(tableauShape (aQ T k hk)).cells:=by
  intro hm
  obtain ⟨j,hj,hje⟩:=(iy T k hk (T.val i)).mp hm
  have he:j=i:=T.property.1 hje
  have hv:=congrArg ZaV he
  omega
end
section
open Polynomial Finset
lemma S6 {F:Type} [Field F] (n:ℕ) (hn:0 < n)
    (x:Fin n → F) (hx:Zcd x) (f:F[X]) (hf:f.degree < n):
    f.coeff (n-1)=∑ i:Fin n,f.eval (x i)/(∏ j ∈ Finset.univ.erase i,(x i-x j)):=by
  have acK:Set.InjOn x (ZbI:Finset (Fin n)):=hx.injOn
  have hb (i:Fin n):(Lagrange.basis ZbI x i).coeff (n-1)=
      (∏ j ∈ Finset.univ.erase i,(x i-x j))⁻¹:=by
    have acB:(Lagrange.basis ZbI x i).natDegree=n-1:=by
      simpa only [Zdq] using Lagrange.natDegree_basis acK (Zat i)
    rw [← acB,Polynomial.coeff_natDegree,Lagrange.leadingCoeff_basis acK (Zat i)]
  have he:=congrArg (fun p:F[X]=> p.coeff (n-1)) (Lagrange.eq_interpolate acK (by simpa using hf))
  simp only [Lagrange.interpolate_apply,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul] at he
  simp_rw [hb] at he
  simpa only [div_eq_mul_inv] using he
lemma Kd {F:Type} [Field F] (n:ℕ) (hn:0 < n)
    (x y:Fin n → F) (hx:Zcd x):
    (∑ i:Fin n,(∏ j:Fin n,(x i-y j))/(∏ j ∈ Finset.univ.erase i,(x i-x j)))=
      (∑ i:Fin n,x i)-(∑ i:Fin n,y i):=by
  let P:F[X]:=∏ i:Fin n,(X-C (x i))
  let Q:F[X]:=∏ i:Fin n,(X-C (y i))
  have hP:P.Monic:=monic_prod_X_sub_C x ZbI
  have hQ:Q.Monic:=monic_prod_X_sub_C y ZbI
  have dP:P.degree=n:=by
    rw [Polynomial.degree_eq_natDegree hP.ne_zero]
    simp only [P,Zgl,Zdq]
  have dQ:Q.degree=n:=by
    rw [Polynomial.degree_eq_natDegree hQ.ne_zero]
    simp only [Q,Zgl,Zdq]
  have hd:(Q-P).degree < n:=by
    have h:=Polynomial.degree_sub_lt_left (dQ.trans dP.symm) hQ.ne_zero (hQ.leadingCoeff.trans hP.leadingCoeff.symm)
    simpa only [dQ] using h
  have he:=S6 n hn x hx (Q-P) hd
  have abr (i:Fin n):P.eval (x i)=0:=by
    simp only [P,Polynomial.eval_prod,ZfZ,Polynomial.eval_X,Polynomial.eval_C]
    exact Finset.prod_eq_zero (Zat i) (sub_self _)
  have heval (i:Fin n):(Q-P).eval (x i)=∏ j:Fin n,(x i-y j):=by
    rw [ZfZ,abr,sub_zero]
    simp only [Q,Polynomial.eval_prod,ZfZ,Polynomial.eval_X,Polynomial.eval_C]
  have hcP:P.coeff (n-1)=-∑ i:Fin n,x i:=by
    simpa only [P,Zdq] using Zgm ZbI x (by simpa using hn)
  have hcQ:Q.coeff (n-1)=-∑ i:Fin n,y i:=by
    simpa only [Q,Zdq] using Zgm ZbI y (by simpa using hn)
  simp only [Polynomial.coeff_sub,hcP,hcQ,heval] at he
  exact he.symm.trans (by ring)
lemma Ud {F:Type} [Field F] (n:ℕ) (hn:0 < n)
    (x y:Fin n → F) (hx:Zcd x):
    (∑ i:Fin n,(∏ j:Fin n,(y j-x i))/(∏ j ∈ Finset.univ.erase i,(x j-x i)))=
      (∑ i:Fin n,y i)-(∑ i:Fin n,x i):=by
  have h:=Kd n hn (fun i=> -x i) (fun i=> -y i) (neg_injective.comp hx)
  simpa only [neg_sub_neg,ZfM] using h
end
section
open Finset
lemma ze {F:Type} [Field F] {n:ℕ} (x y:Fin n → F) (i:Fin n):
    interlacingTransitionWeight x y i=(y i-x i)*
      (∏ j ∈ Finset.univ.erase i,((y j-x i)/(x j-x i))):=by
  rw [Finset.prod_div_distrib,← mul_div_assoc,Zee ZbI (fun j=> y j-x i) (Zat i)]
  rfl
end
section
open Finset
lemma xI {n:ℕ} (x y:Fin n → ℝ)
    (hx:StrictMono x) (hxy:∀ i,x i ≤ y i) (hyx:∀ i j,i < j → y i < x j) (i:Fin n):
    0 < ∏ j ∈ Finset.univ.erase i,((y j-x i)/(x j-x i)):=by
  apply ZdT
  intro j hj
  have hne:j≠i:=(Finset.mem_erase.mp hj).1
  rcases lt_or_gt_of_ne hne with hji|hij
  · apply div_pos_of_neg_of_neg
    · exact sub_neg.mpr (hyx j i hji)
    · exact sub_neg.mpr (hx hji)
  · apply div_pos
    · have h1:=hx hij
      have h2:=hxy j
      linarith
    · exact sub_pos.mpr (hx hij)
lemma interlacingTransitionWeight_nonneg_mono {n:ℕ} (x y:Fin n → ℝ)
    (hx:StrictMono x) (hxy:∀ i,x i ≤ y i) (hyx:∀ i j,i < j → y i < x j) (i:Fin n):
    0 ≤ interlacingTransitionWeight x y i:=by
  rw [ze]
  exact mul_nonneg (sub_nonneg.mpr (hxy i)) (xI x y hx hxy hyx i).le
lemma Cf {n:ℕ} (x y:Fin n → ℝ)
    (hx:StrictMono x) (hxy:∀ i,x i ≤ y i) (hyx:∀ i j,i < j → y i < x j) (i:Fin n):
    0 < interlacingTransitionWeight x y i ↔ x i < y i:=by
  rw [ze,mul_pos_iff_of_pos_right
    (xI x y hx hxy hyx i),sub_pos]
end
section
lemma Q8 (lam:YoungDiagram) (B:ℕ) (hB:lam.cells.card ≤ B):
    (∑ i:Fin B,lam.rowLen i.val)=lam.cells.card:=by
  have h:=ZcF (diagramRowsEquiv lam B hB)
  simpa only [Zef,Zan,ZdI] using h
lemma J3 {lam nu:YoungDiagram} (B:ℕ)
    (hl:lam.cells.card ≤ B) (hn:nu.cells.card ≤ B):
    (∑ i:Fin B,bR nu i)-(∑ i:Fin B,bR lam i)=
      (nu.cells.card:ℝ)-(lam.cells.card:ℝ):=by
  simp only [bR,Zfr]
  have hl':(∑ i:Fin B,(lam.rowLen i.val:ℝ))=(lam.cells.card:ℝ):=by
    exact_mod_cast Q8 lam B hl
  have hn':(∑ i:Fin B,(nu.rowLen i.val:ℝ))=(nu.cells.card:ℝ):=by
    exact_mod_cast Q8 nu B hn
  rw [hl',hn']
  ring
end
section
open Finset
lemma wS (nu:YoungDiagram) (B:ℕ):StrictMono (cp nu (B:=B)):=by
  intro i j hij
  exact neg_lt_neg ((OQ nu B) hij)
lemma xP {lam nu:YoungDiagram} (h:Zaw lam nu) (B:ℕ):
    (∀ i:Fin B,cp nu i ≤ cp lam i) ∧
      (∀ i j:Fin B,i < j → cp lam i < cp nu j):=by
  exact ⟨fun i=> neg_le_neg (VX h.1 B i),
    fun i j hij=> neg_lt_neg (Qa h B i j hij)⟩
lemma w7 {lam nu:YoungDiagram} (h:Zaw lam nu)
    (B:ℕ) (i:Fin B):0 ≤ bx lam nu B i:=
  interlacingTransitionWeight_nonneg_mono _ _ (wS nu B)
    (xP h B).1 (xP h B).2 i
lemma x4 {lam nu:YoungDiagram} (h:Zaw lam nu)
    (B:ℕ) (i:Fin B):
    0 < bx lam nu B i ↔ lam.rowLen i.val < nu.rowLen i.val:=by
  have he:=Cf _ _ (wS nu B)
    (xP h B).1 (xP h B).2 i
  refine he.trans ?_
  simp only [cp,neg_lt_neg_iff,bR,sub_lt_sub_iff_right,Nat.cast_lt]
lemma Bv {lam nu:YoungDiagram} (h:Zaw lam nu)
    (B:ℕ) (hB:0 < B) (hl:lam.cells.card ≤ B) (hn:nu.cells.card ≤ B):
    (∑ i:Fin B,bx lam nu B i)=(nu.cells.card:ℝ)-(lam.cells.card:ℝ):=by
  have hs:=Ud B hB (cp nu) (cp lam)
    (wS nu B).injective
  have he:(∑ i:Fin B,bx lam nu B i)=
      (∑ i:Fin B,bR nu i)-(∑ i:Fin B,bR lam i):=by
    simpa only [bx,interlacingTransitionWeight,cp,ZfM,neg_sub_neg] using hs
  exact he.trans (J3 B hl hn)
lemma yK {lam nu:YoungDiagram} (h:Zaw lam nu)
    (B:ℕ) (hk:lam.cells.card < nu.cells.card) (i:Fin B):
    0 ≤ av lam nu B i:=by
  exact div_nonneg (w7 h B i) (sub_nonneg.mpr (by exact_mod_cast hk.le))
end
section
open QAlgorithms.Papers.Independent.Renew46.P26
lemma Xm {n:ℕ} (T:YoungTableau n):eG T T:=
  ⟨le_rfl,xe T⟩
lemma SC {n:ℕ} (S T:YoungTableau n):eG S T ↔ T=S:=by
  constructor
  · rintro ⟨h,he⟩
    simpa only [xe] using he
  · rintro rfl
    exact Xm _
lemma OG {s n:ℕ} (S:YoungTableau s) (T:YoungTableau (n+1)) (hs:s ≤ n):
    eG S T ↔ eG S (lR T):=by
  constructor
  · rintro ⟨h,he⟩
    exact ⟨hs,(zb T s hs).trans he⟩
  · rintro ⟨h,he⟩
    exact ⟨by omega,(zb T s hs).symm.trans he⟩
lemma AK {s n:ℕ} (S:YoungTableau s) (T:YoungTableau n)
    (B:ℕ) (hB:n ≤ B):0 ≤ ax S T B hB:=by
  unfold ax
  split_ifs
  · apply Finset.prod_nonneg
    intro i _
    split_ifs
    · exact ZbE _
    · norm_num
  · norm_num
lemma x1 {n:ℕ} (S T:YoungTableau n) (B:ℕ) (hB:n ≤ B):
    ax S T B hB=if T=S then 1 else 0:=by
  unfold ax
  rw [SC]
  split_ifs
  · apply Finset.prod_eq_one
    intro i _
    exact if_neg (by have hi:=i.isLt;omega)
  · rfl
end
section
open QAlgorithms.Papers.Independent.Renew46.P26
lemma Go {s n:ℕ} (S:YoungTableau s) (T:YoungTableau (n+1))
    (B:ℕ) (hB:n+1 ≤ B) (hs:s ≤ n):
    ax S T B hB=
      ax S (lR T) B (by omega)*
        Zac (bl S T B hB (Zal n)):=by
  unfold ax
  rw [OG S T hs]
  by_cases he:eG S (lR T)
  · simp only [if_pos he]
    rw [Fin.prod_univ_castSucc]
    simp only [Zdx,if_pos hs]
    congr 1
  · simp only [if_neg he,zero_mul]
lemma stripTableauStepProbability_intermediate_strip {s n:ℕ} (S:YoungTableau s) (T:YoungTableau n)
    (he:eG S T) (xB:Zaw (tableauShape S) (tableauShape T))
    (i:Fin n) (hi:s ≤ i.val):
    Zaw (tableauShape S) (tableauShape (aQ T (i.val+1) (by omega))):=by
  obtain ⟨hs,hprefix⟩:=he
  have hleft:tableauShape S ≤ tableauShape (aQ T (i.val+1) (by omega)):=by
    rw [← hprefix]
    exact Mm T s (i.val+1) (by omega) (by omega)
  exact zi xB hleft (CI T (i.val+1) (by omega))
lemma Gn {s n:ℕ} (S:YoungTableau s) (T:YoungTableau n)
    (B:ℕ) (hB:n ≤ B) (he:eG S T)
    (xB:Zaw (tableauShape S) (tableauShape T)) (i:Fin n) (hi:s ≤ i.val):
    0 ≤ bl S T B hB i:=by
  have hm:=stripTableauStepProbability_intermediate_strip S T he xB i hi
  have Tm:(tableauShape S).cells.card < (tableauShape (aQ T (i.val+1) (by omega))).cells.card:=by
    rw [ts,ts]
    omega
  exact yK hm B Tm _
end
section
lemma horizontalStrip_row_corner_not_mem {lam nu:YoungDiagram} (h:Zaw lam nu)
    (i:ℕ) (hi:lam.rowLen i < nu.rowLen i):(i,nu.rowLen i-1)∉lam.cells:=by
  intro hm
  have hc:=YoungDiagram.mem_iff_lt_rowLen.mp hm
  omega
lemma Ut (nu:YoungDiagram) (i:ℕ) (hpos:0 < nu.rowLen i)
    (hi:n0 nu (i,nu.rowLen i-1)) (j:ℕ):
    (cD nu (i,nu.rowLen i-1) hi).rowLen j=
      if j=i then nu.rowLen i-1 else nu.rowLen j:=by
  by_cases he:j=i
  · subst j
    rw [if_pos rfl]
    apply eq_of_forall_lt_iff
    intro k
    rw [← Zft]
    change (i,k)∈nu.cells.erase (i,nu.rowLen i-1) ↔ k < nu.rowLen i-1
    simp only [Zdo,ne_eq,ZbM,true_and,YoungDiagram.mem_cells,Zft]
    omega
  · rw [if_neg he]
    apply eq_of_forall_lt_iff
    intro k
    rw [← Zft,← Zft]
    change (j,k)∈nu.cells.erase (i,nu.rowLen i-1) ↔ (j,k)∈nu.cells
    simp only [Zdo,ne_eq,ZbM,he,false_and,not_false_eq_true,true_and]
lemma negativeShiftedRows_erase (nu:YoungDiagram) {B:ℕ} (i:Fin B) (hpos:0 < nu.rowLen i.val)
    (hi:n0 nu (i.val,nu.rowLen i.val-1)):
    (fun j:Fin B=> -bR (cD nu (i.val,nu.rowLen i.val-1) hi) j)=
      Zag (fun j:Fin B=> -bR nu j) i (-bR nu i+1):=by
  funext j
  rw [bR,Ut nu i.val hpos hi]
  by_cases he:j=i
  · subst j
    rw [if_pos rfl,ZaK]
    have hn:(nu.rowLen i.val:ℝ)-1=(nu.rowLen i.val-1:ℕ):=by rw [ZcO (by omega:1 ≤ nu.rowLen i.val)];norm_num
    simp only [bR]
    linarith
  · have hv:j.val≠i.val:=fun h=>he (Zak h)
    rw [if_neg hv,Zax he]
    rfl
end
section
open QAlgorithms.Papers.Independent.Renew46.P26
lemma Eh {n:ℕ} {lam nu:YoungDiagram}
    (h:Zaw lam nu) (hnu:nu.cells.card=n+1)
    (B:ℕ) (hB:nu.cells.card ≤ B) (i:Fin B) (hi:lam.rowLen i.val < nu.rowLen i.val):
    ∃ p:cO n nu,dv n nu B hB p=i:=by
  let hc:=bj h i.val hi
  let D:=cD nu (i.val,nu.rowLen i.val-1) hc
  have he:YoungEdge D nu:=eraseYoungCorner_edge nu _ hc
  have hD:D.cells.card=n:=by have hh:=fK he;omega
  let shape:Shape n:=⟨D,hD,(oK D 0).trans_eq hD⟩
  refine ⟨⟨shape,he⟩,?_⟩
  apply Zak
  change (dG he).1=i.val
  rw [rK]
end
section
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
lemma Nr {s n m:ℕ} (S:YoungTableau s) (T:YoungTableau n)
    (h:n=m) (B:ℕ) (hn:n ≤ B) (hm:m ≤ B):
    ax S (dc h T) B hm=ax S T B hn:=by
  cases h
  rfl
lemma Iy {s n:ℕ} (S:YoungTableau s) (T:YoungTableau (n+1))
    (B:ℕ) (hB:n+1 ≤ B):
    bl S T B hB (Zal n)=
      av (tableauShape S) (tableauShape T) B
        ⟨(T.val (Zal n)).1,(fj T (Zal n)).1.trans_le hB⟩:=by
  exact congrArg (fun V:YoungTableau (n+1)=> av
    (tableauShape S) (tableauShape V) B
      ⟨(T.val (Zal n)).1,(fj T (Zal n)).1.trans_le hB⟩)
      (xe T)
lemma AL {lam mu nu:YoungDiagram} (h:YoungEdge mu nu)
    (S:SYT lam) (T:SYT mu) (B:ℕ) (hB:nu.cells.card ≤ B) (hs:lam.cells.card ≤ mu.cells.card):
    ax S.val (ba h T).val B hB=
      ax S.val T.val B (by have hc:=fK h;omega)*
        Zac (av lam nu B
          ⟨(dG h).1,(youngCell_row_lt_card nu _ (iA h).1).trans_le hB⟩):=by
  let U:=dc (fK h) (ba h T).val
  have hb:mu.cells.card+1 ≤ B:=by have hc:=fK h;omega
  have abZ:lR U=T.val:=by
    apply ZaC
    funext i
    change (dc (fK h) (ba h T).val).val i.castSucc=T.val.val i
    rw [jx]
    exact sL h T i
  have hlast:U.val (Zal mu.cells.card)=dG h:=by
    rw [jx]
    exact p4 h T
  have hshape:tableauShape U=nu:=(castYoungTableau_shape _ _).trans (ba h T).property
  have hp:bl S.val U B hb (Zal mu.cells.card)=
      av lam nu B
        ⟨(dG h).1,(youngCell_row_lt_card nu _ (iA h).1).trans_le hB⟩:=by
    rw [Iy,S.property,hshape]
    exact congrArg (av lam nu B) (Zak (congrArg ZaU hlast))
  have hc:=Go S.val U B hb hs
  rw [abZ,hp] at hc
  exact (Nr S.val (ba h T).val (fK h) B hB hb).symm.trans hc
end
section
lemma yB {a b V:Type} [Fintype a] [Fintype b] [AddCommMonoid V]
    (e:a ↪ b) (f:b → V) (h:∀ y,(¬∃ x,e x=y) → f y=0):
    (∑ x:a,f (e x))=∑ y:b,f y:=by
  classical
  calc
    _=∑ y ∈ Finset.univ.image e,f y:=by
      exact (Finset.sum_image (fun x _ y _ hxy=> e.injective hxy)).symm
    _=_:=Zfp (Zfi _) (by
      intro y hy hn
      apply h y
      rintro ⟨x,hx⟩
      exact hn (Finset.mem_image.mpr ⟨x,Zat x,hx⟩))
end
section
open QAlgorithms.Papers.Independent.Renew46.P26
lemma BH {n:ℕ} {lam nu:YoungDiagram}
    (h:Zaw lam nu) (hnu:nu.cells.card=n+1)
    (B:ℕ) (hB:0 < B) (hl:lam.cells.card ≤ B) (hn:nu.cells.card ≤ B):
    (∑ p:cO n nu,bx lam nu B (dv n nu B hn p))=
      (nu.cells.card:ℝ)-(lam.cells.card:ℝ):=by
  have hs:=yB (dv n nu B hn)
    (bx lam nu B) (by
      intro i hi
      by_cases hg:lam.rowLen i.val < nu.rowLen i.val
      · obtain ⟨p,hp⟩:=Eh h hnu B hn i hg
        exact Zcb (hi ⟨p,hp⟩)
      · have hnp:¬0 < bx lam nu B i:=by
          rw [x4 h B i]
          exact hg
        exact le_antisymm (le_of_not_gt hnp) (w7 h B i))
  exact hs.trans (Bv h B hB hl hn)
lemma z5 {n:ℕ} {lam nu:YoungDiagram}
    (h:Zaw lam nu) (hnu:nu.cells.card=n+1)
    (B:ℕ) (hB:0 < B) (hl:lam.cells.card ≤ B) (hn:nu.cells.card ≤ B)
    (hk:lam.cells.card < nu.cells.card):
    (∑ p:cO n nu,av lam nu B (dv n nu B hn p))=1:=by
  unfold av
  rw [← Zeb,BH h hnu B hB hl hn,div_self]
  exact ne_of_gt (sub_pos.mpr (by exact_mod_cast hk))
lemma z3 {n:ℕ} {lam nu:YoungDiagram}
    (h:Zaw lam nu) (p:cO n nu)
    (hg:lam.rowLen (dG p.property).1 < nu.rowLen (dG p.property).1):
    lam ≤ p.val.val:=by
  let c:=dG p.property
  have hc:c=(c.1,nu.rowLen c.1-1):=o_ nu c (tG p.property)
  have hnot:c∉lam.cells:=by
    rw [hc]
    exact horizontalStrip_row_corner_not_mem h c.1 hg
  intro a ha
  change a∈p.val.val.cells
  rw [uA p.property]
  apply Finset.mem_erase.mpr
  refine ⟨?_,h.1 ha⟩
  intro he
  apply hnot
  change c∈lam
  exact (congrArg (fun z:ℕ×ℕ=> z∈lam) he).mp ha
lemma z4 {n:ℕ} {lam nu:YoungDiagram}
    (h:Zaw lam nu) (B:ℕ) (hn:nu.cells.card ≤ B)
    (p:cO n nu) (hp:¬lam ≤ p.val.val):
    bx lam nu B (dv n nu B hn p)=0:=by
  have hnn:=w7 h B (dv n nu B hn p)
  have hnp:¬0 < bx lam nu B (dv n nu B hn p):=by
    intro hpos
    have hg:=(x4 h B _).mp hpos
    exact hp (z3 h p hg)
  exact le_antisymm (le_of_not_gt hnp) hnn
lemma horizontalStripDownProbability_zero_of_not_contains {n:ℕ} {lam nu:YoungDiagram}
    (h:Zaw lam nu) (B:ℕ) (hn:nu.cells.card ≤ B)
    (p:cO n nu) (hp:¬lam ≤ p.val.val):
    av lam nu B (dv n nu B hn p)=0:=by
  unfold av
  rw [z4 h B hn p hp,zero_div]
end
section
set_option maxHeartbeats 1200000
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
lemma Nq (lam nu:YoungDiagram) (S:SYT lam)
    (xB:Zaw lam nu) (B:ℕ) (hB:nu.cells.card ≤ B):
    (∑ T:SYT nu,(ax S.val T.val B hB)^2)=1:=by
  have main:∀ m:ℕ,∀ nu:YoungDiagram,nu.cells.card=m →
      ∀ lam:YoungDiagram,∀ S:SYT lam,Zaw lam nu →
        ∀ B:ℕ,∀ hB:nu.cells.card ≤ B,
          (∑ T:SYT nu,(ax S.val T.val B hB)^2)=1:=by
    intro m
    induction m using Zfu with
    | h m ih=>
      intro nu hnu lam S xB B hB
      by_cases he:lam=nu
      · subst lam
        have abg (T:SYT nu):ax S.val T.val B hB=if T=S then 1 else 0:=by
          by_cases hT:T=S
          · subst T
            rw [x1,if_pos rfl,if_pos rfl]
          · have hval:T.val≠S.val:=fun h=> hT (ZaC h)
            rw [x1,if_neg hval,if_neg hT]
        simp only [abg]
        simp
      · have hle:lam.cells.card ≤ nu.cells.card:=Zby xB.1
        have hlt:lam.cells.card < nu.cells.card:=by
          by_contra hh
          have heq:lam.cells=nu.cells:=Zga xB.1 (by omega)
          exact he (ZcH heq)
        let n:=nu.cells.card-1
        have adC:nu.cells.card=n+1:=by dsimp only [n];omega
        have ad0:n < m:=by omega
        have hEach (p:cO n nu):
            (∑ T:SYT p.val.val,(ax S.val (ba p.property T).val B hB)^2)=
              av lam nu B (dv n nu B hB p):=by
          have hpB:p.val.val.cells.card ≤ B:=by have hc:=fK p.property;omega
          have Zj:lam.cells.card ≤ p.val.val.cells.card:=by have hc:=fK p.property;omega
          let prob:=av lam nu B (dv n nu B hB p)
          have abt:0 ≤ prob:=yK xB B hlt _
          have hcoeff (T:SYT p.val.val):
              (ax S.val (ba p.property T).val B hB)^2=
                (ax S.val T.val B hpB)^2*prob:=by
            have hc:=AL p.property S T B hB Zj
            calc
              _=(ax S.val T.val B hpB*Zac prob)^2:=congrArg (fun x:ℝ=> x^2) hc
              _=_:=by rw [mul_pow,ZbS abt]
          calc
            _=∑ T:SYT p.val.val,(ax S.val T.val B hpB)^2*prob:=
              Zaj rfl (fun T _=> hcoeff T)
            _=(∑ T:SYT p.val.val,(ax S.val T.val B hpB)^2)*prob:=(Zct _ _ _).symm
            _=_:=by
              by_cases hp:lam ≤ p.val.val
              · have hnorm:=ih n ad0 p.val.val p.val.property.1 lam S
                  (zi xB hp p.property.1) B hpB
                rw [hnorm,one_mul]
              · have hz:=horizontalStripDownProbability_zero_of_not_contains xB B hB p hp
                change _*av lam nu B (dv n nu B hB p)=_
                rw [hz,mul_zero]
        have ach:(∑ T:SYT nu,(ax S.val T.val B hB)^2)=
            ∑ p:cO n nu,∑ T:SYT p.val.val,
              (ax S.val (ba p.property T).val B hB)^2:=by
          have h:=(nV n nu adC).sum_comp
            (fun T:SYT nu=> (ax S.val T.val B hB)^2)
          have h':(∑ p:PredecessorTableau n nu,
              (ax S.val (ba p.1.property p.2).val B hB)^2)=
                ∑ T:SYT nu,(ax S.val T.val B hB)^2:=h
          simpa only [Zcz] using h'.symm
        exact ach.trans ((Zaj rfl (fun p _=> hEach p)).trans
          (z5 xB adC B (by omega) (hle.trans hB) hB hlt))
  exact main nu.cells.card nu rfl lam S xB B hB
end
section
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
lemma xr {s n:ℕ} (S:YoungTableau s) (T:YoungTableau n)
    (B:ℕ) (hB:n ≤ B) (h:ax S T B hB≠0):eG S T:=by
  by_contra he
  exact h (if_neg he)
lemma OF {s n:ℕ} {S U:YoungTableau s} {T:YoungTableau n}
    (hS:eG S T) (hU:eG U T):S=U:=by
  obtain ⟨hs,heS⟩:=hS
  obtain ⟨hu,heU⟩:=hU
  exact heS.symm.trans heU
lemma Iz {s n:ℕ} (S U:YoungTableau s) (hSU:S≠U)
    (T:YoungTableau n) (B:ℕ) (hB:n ≤ B):
    ax S T B hB*ax U T B hB=0:=by
  by_cases hS:ax S T B hB=0
  · rw [hS,zero_mul]
  · have hU:ax U T B hB=0:=by
      by_contra hh
      exact hSU (OF (xr S T B hB hS)
        (xr U T B hB hh))
    rw [hU,mul_zero]
end
section
open Matrix
open scoped ComplexConjugate
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
lemma EG {lam nu:YoungDiagram}
    (xB:Zaw lam nu) (B:ℕ) (hB:nu.cells.card ≤ B):
    (bV lam nu B hB)ᴴ*bV lam nu B hB=1:=by
  ext S U
  simp only [Zav,ZaH,bV,Zcs,Zdi]
  by_cases he:S=U
  · subst U
    rw [Zev]
    have hn:=congrArg (fun x:ℝ=> (x:ℂ)) (Nq lam nu S xB B hB)
    push_cast at hn
    convert hn using 1
    apply Zaj rfl
    intro T _
    ring
  · rw [Matrix.one_apply_ne he]
    apply ZcW
    intro T _
    have hv:S.val≠U.val:=fun hh=>he (ZaC hh)
    have hz:=congrArg (fun x:ℝ=> (x:ℂ)) (Iz S.val U.val hv T.val B hB)
    simpa only [ZcZ,ZeI] using hz
end
section
open Matrix
open scoped ComplexConjugate
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
lemma BL {lam:YoungDiagram} (i:Adjacent lam.cells.card) (f:SYT lam → ℂ) (T:SYT lam):
    (dj i *ᵥ f) T=(gJ i T:ℂ)*f T+(k3 i T:ℂ)*f (f8 i T):=by
  rw [dj,q8,
    uG (qh i) (ti i)]
  rfl
lemma stripPieriVector_append {lam mu nu:YoungDiagram} (h:YoungEdge mu nu)
    (B:ℕ) (hB:nu.cells.card ≤ B) (hs:lam.cells.card ≤ mu.cells.card) (f:SYT lam → ℂ) (T:SYT mu):
    (bV lam nu B hB *ᵥ f) (ba h T)=
      (Zac (av lam nu B
        ⟨(dG h).1,(youngCell_row_lt_card nu _ (iA h).1).trans_le hB⟩):ℂ)*
          (bV lam mu B (by have hc:=fK h;omega) *ᵥ f) T:=by
  simp only [ZbH,dotProduct,bV]
  rw [ZaM]
  apply Zaj rfl
  intro S _
  rw [AL h S T B hB hs,ZcZ]
  ring
lemma KY (lam:YoungDiagram) (B:ℕ) (hB:lam.cells.card ≤ B):
    bV lam lam B hB=1:=by
  ext T S
  simp only [bV,x1]
  by_cases h:T=S
  · subst S
    simp only [if_pos rfl,if_true,Zev,Zeg]
  · have hv:T.val≠S.val:=fun hh=>h (ZaC hh)
    rw [if_neg hv,Matrix.one_apply_ne h]
    rfl
lemma XK {lam mu nu:YoungDiagram} (h:YoungEdge mu nu)
    (hm:lam.cells.card ≤ mu.cells.card) (hn:lam.cells.card ≤ nu.cells.card) (i:Adjacent lam.cells.card):
    nc hn i=vH h (nc hm i):=by
  apply ZaC
  rfl
end
section
set_option maxHeartbeats 1000000
open Matrix
open scoped ComplexConjugate
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
lemma Ns {lam nu:YoungDiagram}
    (xB:Zaw lam nu) (B:ℕ) (hB:nu.cells.card ≤ B)
    (i:Adjacent lam.cells.card) (f:SYT lam → ℂ):
    dj (nc (Zby xB.1) i) *ᵥ
      (bV lam nu B hB *ᵥ f)=
    bV lam nu B hB *ᵥ (dj i *ᵥ f):=by
  have main:∀ m:ℕ,∀ nu:YoungDiagram,nu.cells.card=m →
      ∀ xB:Zaw lam nu,∀ hB:nu.cells.card ≤ B,∀ f:SYT lam → ℂ,
      dj (nc (Zby xB.1) i) *ᵥ
        (bV lam nu B hB *ᵥ f)=
      bV lam nu B hB *ᵥ (dj i *ᵥ f):=by
    intro m
    induction m using Zfu with
    | h m ih=>
      intro nu hnu xB hB f
      by_cases heq:lam=nu
      · subst nu
        have hi:nc (Zby xB.1) i=i:=by apply ZaC;rfl
        simp only [KY,ZbW,hi]
      · have hle:lam.cells.card ≤ nu.cells.card:=Zby xB.1
        have hlt:lam.cells.card < nu.cells.card:=by
          by_contra hh
          exact heq (ZcH (Zga xB.1 (by omega)))
        let n:=nu.cells.card-1
        have hn:nu.cells.card=n+1:=by dsimp only [n];omega
        funext T
        obtain ⟨mu,Wo,U,hmu,he⟩:=rH nu n hn T
        have hmB:mu.cells.card ≤ B:=by have hh:=fK Wo;omega
        have Zj:lam.cells.card ≤ mu.cells.card:=by omega
        let j:=nc Zj i
        have hi:nc (Zby xB.1) i=vH Wo j:=XK Wo Zj _ i
        rw [← he,hi,BL,sM,tg,
          ← sA]
        rw [stripPieriVector_append Wo B hB Zj f U,
          stripPieriVector_append Wo B hB Zj f (f8 j U),
          stripPieriVector_append Wo B hB Zj (dj i *ᵥ f) U]
        by_cases aab:lam ≤ mu
        · have hs:Zaw lam mu:=zi xB aab Wo.1
          have hsmall:n < m:=by omega
          have hIH:=ih n hsmall mu hmu hs hmB f
          have hrow:=congrFun hIH U
          rw [BL] at hrow
          linear_combination (Zac (av lam nu B
            ⟨(dG Wo).1,(youngCell_row_lt_card nu _ (iA Wo).1).trans_le hB⟩):ℂ)*hrow
        · let shape:Shape n:=⟨mu,hmu,(oK mu 0).trans_eq hmu⟩
          let p:cO n nu:=⟨shape,Wo⟩
          have hz:av lam nu B
              ⟨(dG Wo).1,(youngCell_row_lt_card nu _ (iA Wo).1).trans_le hB⟩=0:=
            horizontalStripDownProbability_zero_of_not_contains xB B hB p aab
          simp only [hz,ZeZ,ZeI,mul_zero,zero_mul,add_zero]
  exact main nu.cells.card nu rfl xB hB f
end
section
open QAlgorithms.Papers.Independent.Renew46.P26
lemma Fk {n:ℕ} (i:Adjacent n) (k:ℕ) (hk:k≠i.val.val+1) (j:Fin n):
    (adjacentPerm i j).val < k ↔ j.val < k:=by
  by_cases h0:j=i.val
  · subst j
    rw [adjacentPerm,ZdG]
    change i.val.val+1 < k ↔ i.val.val < k
    omega
  · by_cases h1:j=nextPosition i
    · subst j
      rw [adjacentPerm,Zec]
      change i.val.val < k ↔ i.val.val+1 < k
      omega
    · rw [adjacentPerm,ZcY h0 h1]
lemma AJ {n:ℕ} (T:YoungTableau n) (i:Adjacent n)
    (hr:(T.val i.val).1≠(T.val (nextPosition i)).1) (hc:(T.val i.val).2≠(T.val (nextPosition i)).2)
    (k:ℕ) (hk:k ≤ n) (hi:k ≤ i.val.val):
    aQ (kh T i hr hc) k hk=aQ T k hk:=by
  apply ZaC
  funext j
  change T.val (adjacentPerm i (Zaz hk j))=T.val (Zaz hk j)
  have h0:Zaz hk j≠i.val:=by intro he;have hv:=congrArg ZaV he;change j.val=i.val.val at hv;have hj:=j.isLt;omega
  have h1:Zaz hk j≠nextPosition i:=by intro he;have hv:=congrArg ZaV he;have hj:=j.isLt;change j.val=i.val.val+1 at hv;omega
  rw [adjacentPerm,ZcY h0 h1]
lemma swapYoungTableau_prefix_shape {n:ℕ} (T:YoungTableau n) (i:Adjacent n)
    (hr:(T.val i.val).1≠(T.val (nextPosition i)).1) (hc:(T.val i.val).2≠(T.val (nextPosition i)).2)
    (k:ℕ) (hk:k ≤ n) (hi:k≠i.val.val+1):
    tableauShape (aQ (kh T i hr hc) k hk)=tableauShape (aQ T k hk):=by
  apply ZcH
  ext c
  rw [iy,iy]
  constructor
  · rintro ⟨j,hj,he⟩
    exact ⟨adjacentPerm i j,(Fk i k hi j).mpr hj,he⟩
  · rintro ⟨j,hj,he⟩
    refine ⟨adjacentPerm i j,(Fk i k hi j).mpr hj,?_⟩
    change T.val (adjacentPerm i (adjacentPerm i j))=c
    simpa only [adjacentPerm,Equiv.swap_apply_self] using he
lemma Hj {s n:ℕ} (S:YoungTableau s) (T:YoungTableau n) (i:Adjacent n)
    (hr:(T.val i.val).1≠(T.val (nextPosition i)).1) (hc:(T.val i.val).2≠(T.val (nextPosition i)).2)
    (hi:s ≤ i.val.val):
    eG S (kh T i hr hc) ↔ eG S T:=by
  have hs:s ≤ n:=by have hii:=i.val.isLt;omega
  constructor
  · rintro ⟨h,he⟩
    exact ⟨h,(AJ T i hr hc s hs hi).symm.trans he⟩
  · rintro ⟨h,he⟩
    exact ⟨h,(AJ T i hr hc s hs hi).trans he⟩
end
section
open QAlgorithms.Papers.Independent.Renew46.P26
lemma Qf {a:Type*} [Fintype a] [DecidableEq a]
    (f g:a → ℝ) (i j:a) (hij:i≠j) (r:ℝ)
    (hrest:∀ k,k≠i → k≠j → f k=g k)
    (aak:f i*f j*(r-1)=g i*g j*(r+1)):
    (∏ k,f k)*(r-1)=(∏ k,g k)*(r+1):=by
  have hp (u:a → ℝ):(∏ k,u k)=u i*u j*∏ k ∈ (Finset.univ.erase i).erase j,u k:=by
    rw [← Zee _ _ (Zat i)]
    rw [← Zee _ _ (Finset.mem_erase.mpr ⟨hij.symm,Zat j⟩)]
    ring
  have he:(∏ k ∈ (Finset.univ.erase i).erase j,f k)=∏ k ∈ (Finset.univ.erase i).erase j,g k:=by
    apply ZeJ rfl
    intro k hk
    exact hrest k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1
  rw [hp f,hp g,he]
  linear_combination (∏ k ∈ (Finset.univ.erase i).erase j,g k)*aak
lemma Dx {s n:ℕ} (S:YoungTableau s) (T:YoungTableau n)
    (B:ℕ) (hB:n ≤ B) (he:eG S T)
    (xB:Zaw (tableauShape S) (tableauShape T)):
    (ax S T B hB)^2=
      ∏ i:Fin n,(if s ≤ i.val then bl S T B hB i else 1):=by
  unfold ax
  rw [if_pos he,← Finset.prod_pow]
  apply ZeJ rfl
  intro i _
  by_cases hi:s ≤ i.val
  · rw [if_pos hi,if_pos hi,ZbS (Gn S T B hB he xB i hi)]
  · simp only [if_neg hi,one_pow]
lemma Dd {s n:ℕ} (S:YoungTableau s) (T:YoungTableau n)
    (B:ℕ) (hB:n ≤ B) (i:Adjacent n)
    (hr:(T.val i.val).1≠(T.val (nextPosition i)).1)
    (hc:(T.val i.val).2≠(T.val (nextPosition i)).2)
    (j:Fin n) (hj0:j≠i.val) (hj1:j≠nextPosition i):
    bl S (kh T i hr hc) B hB j=
      bl S T B hB j:=by
  have hprefix:=swapYoungTableau_prefix_shape T i hr hc (j.val+1) (by omega)
    (by intro he;exact hj0 (Zak (by omega)))
  have aaT:(kh T i hr hc).val j=T.val j:=by
    change T.val (adjacentPerm i j)=T.val j
    rw [adjacentPerm,ZcY hj0 hj1]
  unfold bl
  rw [hprefix]
  exact congrArg (av (tableauShape S)
    (tableauShape (aQ T (j.val+1) (by omega))) B)
      (Zak (congrArg ZaU aaT))
end
section
open QAlgorithms.Papers.Independent.Renew46.P26
lemma AS {n:ℕ} (T:YoungTableau n) (j:Fin n):
    n0 (tableauShape (aQ T (j.val+1) (by omega))) (T.val j):=by
  refine ⟨(iy T _ _ _).mpr ⟨j,by omega,rfl⟩,?_⟩
  intro c hc hjc
  obtain ⟨k,hk,rfl⟩:=(iy T _ _ _).mp hc
  have hle:=uS T j k hjc
  have hkj:k=j:=Zak (by change j.val ≤ k.val at hle;omega)
  exact congrArg T.val hkj
lemma Bq {n:ℕ} (T:YoungTableau n) (j:Fin n):
    (tableauShape (aQ T j.val (by omega))).cells=
      (tableauShape (aQ T (j.val+1) (by omega))).cells.erase (T.val j):=by
  ext c
  rw [Zdo,iy,iy]
  constructor
  · rintro ⟨k,hk,he⟩
    refine ⟨?_,⟨k,by omega,he⟩⟩
    intro hh
    have hkj:=T.property.1 (he.trans hh)
    have hv:=congrArg ZaV hkj
    omega
  · rintro ⟨hne,k,hk,he⟩
    have hkj:k≠j:=by intro hh;exact hne (he.symm.trans (congrArg T.val hh))
    have hv:k.val≠j.val:=fun hh=>hkj (Zak hh)
    exact ⟨k,by omega,he⟩
end
section
open Finset
lemma zd {n:ℕ} (x y:Fin n → ℝ) (hx:Zcd x)
    (a i:Fin n) (hi:i≠a) (abg:x a+1-x i≠0):
    interlacingTransitionWeight (Zag x a (x a+1)) y i*(x a+1-x i)=
      interlacingTransitionWeight x y i*(x a-x i):=by
  let x':=Zag x a (x a+1)
  let S:=(Finset.univ.erase i).erase a
  let K:=∏ j ∈ S,(x j-x i)
  have ha:a∈Finset.univ.erase i:=Finset.mem_erase.mpr ⟨Zbg hi,Zat a⟩
  have hbase:x a-x i≠0:=sub_ne_zero.mpr (fun h=> hi (hx h).symm)
  have hK:K≠0:=by
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    have hji:j≠i:=(Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    exact sub_ne_zero.mpr (fun he=> hji (hx he))
  have hN:(∏ j:Fin n,(y j-x' i))=∏ j:Fin n,(y j-x i):=by
    rw [show x' i=x i from Zax hi _ _]
  have hD:(∏ j ∈ Finset.univ.erase i,(x j-x i))=(x a-x i)*K:=
    (Zee (Finset.univ.erase i) (fun j=> x j-x i) ha).symm
  have hD':(∏ j ∈ Finset.univ.erase i,(x' j-x' i))=(x a+1-x i)*K:=by
    rw [← Zee (Finset.univ.erase i) (fun j=> x' j-x' i) ha]
    rw [show x' a=x a+1 from ZaK _ _ _,show x' i=x i from Zax hi _ _]
    congr 1
    apply ZeJ rfl
    intro j hj
    rw [show x' j=x j from Zax (Finset.mem_erase.mp hj).1 _ _]
  change interlacingTransitionWeight x' y i*(x a+1-x i)=_
  unfold interlacingTransitionWeight
  rw [hN,hD,hD']
  field_simp
lemma FF {n:ℕ} (x y:Fin n → ℝ) (hx:Zcd x)
    (a b:Fin n) (hab:a≠b) (ha:x a+1-x b≠0) (hb:x b+1-x a≠0):
    interlacingTransitionWeight x y a*interlacingTransitionWeight (Zag x a (x a+1)) y b*
      (x b-x a-1)=
    interlacingTransitionWeight x y b*interlacingTransitionWeight (Zag x b (x b+1)) y a*
      (x b-x a+1):=by
  have hA:=zd x y hx a b hab.symm ha
  have hB:=zd x y hx b a hab hb
  have hA':interlacingTransitionWeight (Zag x a (x a+1)) y b*(x b-x a-1)=
      interlacingTransitionWeight x y b*(x b-x a):=by linarith
  calc
    _=interlacingTransitionWeight x y a*
        (interlacingTransitionWeight (Zag x a (x a+1)) y b*(x b-x a-1)):=by ring
    _=interlacingTransitionWeight x y a*(interlacingTransitionWeight x y b*(x b-x a)):=congrArg _ hA'
    _=interlacingTransitionWeight x y b*(interlacingTransitionWeight x y a*(x b-x a)):=by ring
    _=interlacingTransitionWeight x y b*
        (interlacingTransitionWeight (Zag x b (x b+1)) y a*(x b-x a+1)):=by
      congr 1
      convert hB.symm using 1 <;> ring
    _=_:=by ring
end
section
lemma H3 {lam nu:YoungDiagram} (h:Zaw lam nu)
    (B:ℕ) (a b:Fin B) (hab:a≠b)
    (ha:lam.rowLen a.val < nu.rowLen a.val) (hb:lam.rowLen b.val < nu.rowLen b.val):
    bx lam nu B b*
      bx lam (cD nu (b.val,nu.rowLen b.val-1) (bj h b.val hb)) B a*
      (bR nu b-bR nu a-1)=
    bx lam nu B a*
      bx lam (cD nu (a.val,nu.rowLen a.val-1) (bj h a.val ha)) B b*
      (bR nu b-bR nu a+1):=by
  let Da:=cD nu (a.val,nu.rowLen a.val-1) (bj h a.val ha)
  let Db:=cD nu (b.val,nu.rowLen b.val-1) (bj h b.val hb)
  let u:Fin B → ℝ:=cp nu
  let v:Fin B → ℝ:=cp lam
  have hDa:cp Da (B:=B)=Zag u a (u a+1):=
    negativeShiftedRows_erase nu a (by omega) (bj h a.val ha)
  have hDb:cp Db (B:=B)=Zag u b (u b+1):=
    negativeShiftedRows_erase nu b (by omega) (bj h b.val hb)
  have abH:u a+1-u b≠0:=by
    intro he
    have heq:cp Da a=cp Da b:=by
      rw [hDa,ZaK,Zax hab.symm]
      exact sub_eq_zero.mp he
    exact hab ((wS Da B).injective heq)
  have abG:u b+1-u a≠0:=by
    intro he
    have heq:cp Db b=cp Db a:=by
      rw [hDb,ZaK,Zax hab]
      exact sub_eq_zero.mp he
    exact hab.symm ((wS Db B).injective heq)
  have hraw:bx lam nu B a*bx lam Da B b*(u b-u a-1)=
      bx lam nu B b*bx lam Db B a*(u b-u a+1):=by
    unfold bx
    rw [hDa,hDb]
    exact FF u v (wS nu B).injective a b hab abH abG
  dsimp only [u,cp] at hraw
  linear_combination hraw
lemma Dl {lam nu:YoungDiagram} (h:Zaw lam nu)
    (B:ℕ) (a b:Fin B) (hab:a≠b)
    (ha:lam.rowLen a.val < nu.rowLen a.val) (hb:lam.rowLen b.val < nu.rowLen b.val):
    av lam nu B b*
      av lam (cD nu (b.val,nu.rowLen b.val-1) (bj h b.val hb)) B a*
      (bR nu b-bR nu a-1)=
    av lam nu B a*
      av lam (cD nu (a.val,nu.rowLen a.val-1) (bj h a.val ha)) B b*
      (bR nu b-bR nu a+1):=by
  have hpos:0 < nu.cells.card:=Finset.card_pos.mpr ⟨_,(bj h a.val ha).1⟩
  have Tm (i:Fin B) (hi:lam.rowLen i.val < nu.rowLen i.val):
      ((cD nu (i.val,nu.rowLen i.val-1) (bj h i.val hi)).cells.card:ℝ)=
        (nu.cells.card:ℝ)-1:=by
    change ((nu.cells.erase (i.val,nu.rowLen i.val-1)).card:ℝ)=_
    rw [Finset.card_erase_of_mem (bj h i.val hi).1,ZcO (by omega:1 ≤ nu.cells.card),Zcx]
  unfold av
  rw [Tm a ha,Tm b hb]
  have hraw:=congrArg (fun x:ℝ=> x*((nu.cells.card:ℝ)-(lam.cells.card:ℝ))⁻¹*
      ((nu.cells.card:ℝ)-1-(lam.cells.card:ℝ))⁻¹) (H3 h B a b hab ha hb)
  convert hraw using 1 <;> simp only [div_eq_mul_inv] <;> ring
end
section
set_option maxHeartbeats 200000
open QAlgorithms.Papers.Independent.Renew46.P26
lemma xW {s n:ℕ} (S:YoungTableau s) (T:YoungTableau n)
    (he:eG S T) (j:Fin n) (hj:s ≤ j.val):T.val j∉(tableauShape S).cells:=by
  obtain ⟨hs,hprefix⟩:=he
  rw [← hprefix]
  exact GF T s hs j hj
lemma D3 {s n:ℕ} (S:YoungTableau s) (T:YoungTableau n)
    (B:ℕ) (hB:n ≤ B) (he:eG S T)
    (xB:Zaw (tableauShape S) (tableauShape T))
    (i:Adjacent n) (hi:s ≤ i.val.val)
    (hr:(T.val i.val).1≠(T.val (nextPosition i)).1)
    (hc:(T.val i.val).2≠(T.val (nextPosition i)).2):
    let U:=kh T i hr hc
    let r:ℝ:=(boxContent (T.val (nextPosition i))-boxContent (T.val i.val):ℤ)
    bl S T B hB i.val*bl S T B hB (nextPosition i)*(r-1)=
      bl S U B hB i.val*bl S U B hB (nextPosition i)*(r+1):=by
  let U:=kh T i hr hc
  let nu:=tableauShape (aQ T (i.val.val+2) (by have hii:=i.property;omega))
  let a:Fin B:=⟨(T.val i.val).1,(fj T i.val).1.trans_le hB⟩
  let b:Fin B:=⟨(T.val (nextPosition i)).1,(fj T (nextPosition i)).1.trans_le hB⟩
  have hUi:U.val i.val=T.val (nextPosition i):=by
    change T.val (adjacentPerm i i.val)=_
    rw [adjacentPerm,ZdG]
  have hUj:U.val (nextPosition i)=T.val i.val:=by
    change T.val (adjacentPerm i (nextPosition i))=_
    rw [adjacentPerm,Zec]
  have hshape:tableauShape (aQ U (i.val.val+2) (by have hii:=i.property;omega))=nu:=
    swapYoungTableau_prefix_shape T i hr hc _ _ (by omega)
  have hcb:n0 nu (T.val (nextPosition i)):=AS T (nextPosition i)
  have hca:n0 nu (T.val i.val):=by
    have hh:=AS U (nextPosition i)
    rw [hUj] at hh
    exact hshape ▸ hh
  have Ya:Zaw (tableauShape S) nu:=
    stripTableauStepProbability_intermediate_strip S T he xB (nextPosition i) (by change s ≤ i.val.val+1;omega)
  have ha:(tableauShape S).rowLen a.val < nu.rowLen a.val:=by
    have hnot:=xW S T he i.val hi
    have hl:(tableauShape S).rowLen (T.val i.val).1 ≤ (T.val i.val).2:=by
      by_contra hh
      exact hnot (YoungDiagram.mem_iff_lt_rowLen.mpr (lt_of_not_ge hh))
    have hh:=qO nu _ hca
    change (tableauShape S).rowLen (T.val i.val).1 < nu.rowLen (T.val i.val).1
    omega
  have hb:(tableauShape S).rowLen b.val < nu.rowLen b.val:=by
    have hnot:=xW S T he (nextPosition i) (by change s ≤ i.val.val+1;omega)
    have hl:(tableauShape S).rowLen (T.val (nextPosition i)).1 ≤ (T.val (nextPosition i)).2:=by
      by_contra hh
      exact hnot (YoungDiagram.mem_iff_lt_rowLen.mpr (lt_of_not_ge hh))
    have hh:=qO nu _ hcb
    change (tableauShape S).rowLen (T.val (nextPosition i)).1 < nu.rowLen (T.val (nextPosition i)).1
    omega
  have hab:a≠b:=by intro hh;exact hr (congrArg ZaV hh)
  have hcellA:=o_ nu _ hca
  have hcellB:=o_ nu _ hcb
  have hmu:tableauShape (aQ T (i.val.val+1) (by omega))=
      cD nu (b.val,nu.rowLen b.val-1) (bj Ya b.val hb):=by
    apply ZcH
    have herase:=Bq T (nextPosition i)
    change (tableauShape (aQ T (i.val.val+1) (by omega))).cells=nu.cells.erase (T.val (nextPosition i)) at herase
    exact herase.trans (congrArg (fun c=>nu.cells.erase c) hcellB)
  have ad1:tableauShape (aQ U (i.val.val+1) (by omega))=
      cD nu (a.val,nu.rowLen a.val-1) (bj Ya a.val ha):=by
    apply ZcH
    have herase:=Bq U (nextPosition i)
    change (tableauShape (aQ U (i.val.val+1) (by omega))).cells=
      (tableauShape (aQ U (i.val.val+2) (by have hii:=i.property;omega))).cells.erase (U.val (nextPosition i)) at herase
    rw [hshape,hUj] at herase
    exact herase.trans (congrArg (fun c=>nu.cells.erase c) hcellA)
  have aaQ:bR nu b-bR nu a=
      ((boxContent (T.val (nextPosition i))-boxContent (T.val i.val):ℤ):ℝ):=by
    have hA:=qO nu _ hca
    have hB':=qO nu _ hcb
    dsimp only [bR,a,b]
    rw [hA,hB']
    simp only [Zcw,Zcx,Int.cast_sub,boxContent,Int.cast_natCast]
    ring
  have hh:=Dl Ya B a b hab ha hb
  rw [aaQ] at hh
  have hp0:bl S T B hB i.val=
      av (tableauShape S)
        (cD nu (b.val,nu.rowLen b.val-1) (bj Ya b.val hb)) B a:=
    congrArg (fun D=>av (tableauShape S) D B a) hmu
  have hp1:bl S T B hB (nextPosition i)=
      av (tableauShape S) nu B b:=rfl
  have hp2:bl S U B hB i.val=
      av (tableauShape S)
        (cD nu (a.val,nu.rowLen a.val-1) (bj Ya a.val ha)) B b:=by
    unfold bl
    rw [ad1]
    exact congrArg (av (tableauShape S) _ B)
      (Zak (congrArg ZaU hUi))
  have hp3:bl S U B hB (nextPosition i)=
      av (tableauShape S) nu B a:=by
    unfold bl
    change av (tableauShape S)
      (tableauShape (aQ U (i.val.val+2) (by have hii:=i.property;omega))) B
        ⟨(U.val (nextPosition i)).1,_⟩=_
    rw [hshape]
    exact congrArg (av (tableauShape S) nu B)
      (Zak (congrArg ZaU hUj))
  change bl S T B hB i.val*bl S T B hB (nextPosition i)*_=
    bl S U B hB i.val*bl S U B hB (nextPosition i)*_
  rw [hp0,hp1,hp2,hp3]
  linear_combination hh
end
section
lemma Mo (c A B:ℝ) (hc:-1 ≤ c ∧ c ≤ 1)
    (hA:0 ≤ A) (hB:0 ≤ B) (hbal:(1-c)*A=(1+c)*B):
    c*Zac A+Zac (1-c^2)*Zac B=Zac A ∧
      Zac (1-c^2)*Zac A-c*Zac B=Zac B:=by
  have hs:0 ≤ 1-c^2:=by nlinarith [hc.1,hc.2]
  have heA:Zac (1-c^2)*Zac B=(1-c)*Zac A:=by
    apply (sq_eq_sq₀ (mul_nonneg (ZbE _) (ZbE _))
      (mul_nonneg (by linarith [hc.2]) (ZbE _))).mp
    rw [mul_pow,mul_pow,ZbS hs,ZbS hB,ZbS hA]
    nlinarith [congrArg (fun x:ℝ=> (1-c)*x) hbal]
  have heB:Zac (1-c^2)*Zac A=(1+c)*Zac B:=by
    apply (sq_eq_sq₀ (mul_nonneg (ZbE _) (ZbE _))
      (mul_nonneg (by linarith [hc.1]) (ZbE _))).mp
    rw [mul_pow,mul_pow,ZbS hs,ZbS hA,ZbS hB]
    nlinarith [congrArg (fun x:ℝ=> (1+c)*x) hbal]
  constructor <;> linarith
lemma Mj (r A B:ℝ) (hr:r≠0)
    (hbal:A*(r-1)=B*(r+1)):(1-r⁻¹)*A=(1+r⁻¹)*B:=by
  field_simp
  nlinarith [hbal]
end
section
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
lemma ED {s n:ℕ} (S:YoungTableau s) (T:YoungTableau n)
    (B:ℕ) (hB:n ≤ B)
    (xB:Zaw (tableauShape S) (tableauShape T))
    (i:Adjacent n) (hi:s ≤ i.val.val)
    (hr:(T.val i.val).1≠(T.val (nextPosition i)).1)
    (hc:(T.val i.val).2≠(T.val (nextPosition i)).2):
    let U:=kh T i hr hc
    let r:ℝ:=(boxContent (T.val (nextPosition i))-boxContent (T.val i.val):ℤ)
    (ax S T B hB)^2*(r-1)=(ax S U B hB)^2*(r+1):=by
  let U:=kh T i hr hc
  let r:ℝ:=(boxContent (T.val (nextPosition i))-boxContent (T.val i.val):ℤ)
  change (ax S T B hB)^2*(r-1)=(ax S U B hB)^2*(r+1)
  have abP:Zaw (tableauShape S) (tableauShape U):=by
    rw [swapYoungTableau_shape]
    exact xB
  by_cases he:eG S T
  · have heU:eG S U:=(Hj S T i hr hc hi).mpr he
    rw [Dx S T B hB he xB,Dx S U B hB heU abP]
    apply Qf _ _ i.val (nextPosition i) (uL i)
    · intro j hj0 hj1
      by_cases hj:s ≤ j.val
      · simp only [if_pos hj]
        exact (Dd S T B hB i hr hc j hj0 hj1).symm
      · simp only [if_neg hj]
    · have hi':s ≤ (nextPosition i).val:=by change s ≤ i.val.val+1;omega
      simp only [if_pos hi,if_pos hi']
      exact D3 S T B hB he xB i hi hr hc
  · have heU:¬eG S U:=fun hh=>he ((Hj S T i hr hc hi).mp hh)
    simp only [ax,if_neg he,if_neg heU,zero_pow (by norm_num:2≠0),zero_mul]
lemma A3 {s:ℕ} {nu:YoungDiagram}
    (S:YoungTableau s) (T:SYT nu) (B:ℕ) (hB:nu.cells.card ≤ B)
    (xB:Zaw (tableauShape S) nu)
    (i:Adjacent nu.cells.card) (hi:s ≤ i.val.val) (hc:lS T i):
    gJ i T*ax S T.val B hB+
      k3 i T*ax S (f8 i T).val B hB=
        ax S T.val B hB:=by
  have abl:Zaw (tableauShape S) (tableauShape T.val):=T.property.symm ▸ xB
  have hbal:=ED S T.val B hB abl i hi hc.1 hc.2
  have hne:(lI i T:ℝ)≠0:=by exact_mod_cast rg i T
  rw [qa i T hc]
  have hh:=Mo (gJ i T)
    ((ax S T.val B hB)^2)
    ((ax S (sP T i hc.1 hc.2).val B hB)^2)
    (abs_le.mp (tableauCosine_abs_le_one i T)) (sq_nonneg _) (sq_nonneg _)
    (Mj _ _ _ hne hbal)
  simpa only [Real.sqrt_sq (AK S T.val B hB),
    Real.sqrt_sq (AK S (sP T i hc.1 hc.2).val B hB),
    k3] using hh.1
lemma zX {s:ℕ} {nu:YoungDiagram}
    (S:YoungTableau s) (T:SYT nu) (B:ℕ) (hB:nu.cells.card ≤ B)
    (xB:Zaw (tableauShape S) nu)
    (i:Adjacent nu.cells.card) (hi:s ≤ i.val.val) (hc:¬lS T i):
    gJ i T*ax S T.val B hB+
      k3 i T*ax S (f8 i T).val B hB=
        ax S T.val B hB:=by
  rw [tableauSine_of_not_canSwap i T hc,zero_mul,add_zero]
  by_cases he:eG S T.val
  · have hrow:(T.val.val i.val).1=(T.val.val (nextPosition i)).1:=by
      by_contra hr
      have hcol:(T.val.val i.val).2=(T.val.val (nextPosition i)).2:=by
        by_contra hcol
        exact hc ⟨hr,hcol⟩
      have ha:T.val.val i.val∈nu.cells:=by
        have hm:T.val.val i.val∈(tableauShape T.val).cells:=Finset.mem_image.mpr ⟨i.val,Zat _,rfl⟩
        exact (congrArg (fun D:YoungDiagram=> T.val.val i.val∈D.cells) T.property).mp hm
      have hb:T.val.val (nextPosition i)∈nu.cells:=by
        have hm:T.val.val (nextPosition i)∈(tableauShape T.val).cells:=Finset.mem_image.mpr ⟨nextPosition i,Zat _,rfl⟩
        exact (congrArg (fun D:YoungDiagram=> T.val.val (nextPosition i)∈D.cells) T.property).mp hm
      have hna:=xW S T.val he i.val hi
      have hnb:=xW S T.val he (nextPosition i) (by change s ≤ i.val.val+1;omega)
      have heq:=xB.2 _ ha hna _ hb hnb hcol
      exact uL i (T.val.property.1 heq)
    have aed:gJ i T=1:=by
      simp only [gJ,lI,sC T.val i hrow,
        Int.cast_one,inv_one]
    rw [aed,one_mul]
  · have hz:ax S T.val B hB=0:=if_neg he
    rw [hz,mul_zero]
lemma Az {s:ℕ} {nu:YoungDiagram}
    (S:YoungTableau s) (T:SYT nu) (B:ℕ) (hB:nu.cells.card ≤ B)
    (xB:Zaw (tableauShape S) nu)
    (i:Adjacent nu.cells.card) (hi:s ≤ i.val.val):
    gJ i T*ax S T.val B hB+
      k3 i T*ax S (f8 i T).val B hB=
        ax S T.val B hB:=by
  by_cases hc:lS T i
  · exact A3 S T B hB xB i hi hc
  · exact zX S T B hB xB i hi hc
end
section
open Matrix
open scoped ComplexConjugate
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
lemma D1 {s:ℕ} {nu:YoungDiagram}
    (S:YoungTableau s) (B:ℕ) (hB:nu.cells.card ≤ B)
    (xB:Zaw (tableauShape S) nu)
    (i:Adjacent nu.cells.card) (hi:s ≤ i.val.val):
    dj i *ᵥ (fun T:SYT nu=> (ax S T.val B hB:ℂ))=
      (fun T:SYT nu=> (ax S T.val B hB:ℂ)):=by
  funext T
  change (pR (qh i) (gJ i) (k3 i) *ᵥ
    (fun T:SYT nu=> (ax S T.val B hB:ℂ))) T=_
  rw [q8,uG (qh i) (ti i)]
  have hh:=congrArg (fun x:ℝ=> (x:ℂ))
    (Az S T B hB xB i hi)
  simpa only [Complex.ofReal_add,ZcZ,qh,ZaQ] using hh
lemma Fu {lam nu:YoungDiagram}
    (xB:Zaw lam nu) (B:ℕ) (hB:nu.cells.card ≤ B)
    (i:Adjacent nu.cells.card) (hi:lam.cells.card ≤ i.val.val):
    dj i*bV lam nu B hB=bV lam nu B hB:=by
  ext T S
  have hs:Zaw (tableauShape S.val) nu:=by simpa only [S.property] using xB
  exact congrFun (D1 S.val B hB hs i hi) T
end
section
open Matrix
open scoped ComplexConjugate
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
lemma TU {nu:YoungDiagram} (p:aT nu):nu.cells.card∈m3 p:=by
  cases p with
  | empty=>simp only [m3,ZdJ,Zeh,Zfq]
  | snoc p h hs=>exact Finset.mem_insert_self _ _
end
section
namespace HookContent
end HookContent
end
section
namespace HookContent
end HookContent
end
section
namespace HookContent
end HookContent
end
section
set_option maxHeartbeats 1000000
open Matrix
open scoped Matrix ComplexConjugate
lemma fourierNormalization_square {G:Type} [Fintype G] (d:ℕ):
    star (bE (G:=G) d)*bE (G:=G) d=
      (d:ℂ)/(Zaa G:ℂ):=by
  simp only [bE,Zcs,Zdi,← ZcZ,
    ZeS (div_nonneg (ZbU _) (ZbU _)),Complex.ofReal_div,
    Complex.ofReal_natCast]
lemma Kb {a:Type} [Fintype a] [DecidableEq a] (A B:Op a):
    (∑ i:a,∑ j:a,star (A i j)*B i j)=(Aᴴ*B).trace:=by
  simp only [ZdA,Matrix.diag_apply,Zav,ZaH]
  rw [ZbX]
lemma Ig {G L:Type} [Group G] [Fintype G] [Fintype L]
    (d:L → ℕ) (r:(l:L) → G →* Zab (Fin (d l)) ℂ)
    (aag:∀ g:G,(∑ l:L,((d l:ℂ)/(Zaa G:ℂ))*(r l g:Op (Fin (d l))).trace)=
      if g=1 then 1 else 0):
    (eM d r)ᴴ*eM d r=1:=by
  ext g h
  simp only [Zav,ZaH,eM,Zcz,
    Zbx,star_mul,mul_assoc]
  have hs (l:L):
      (∑ i:Fin (d l),∑ j:Fin (d l),star ((r l g:Op (Fin (d l))) i j)*
        (star (bE (G:=G) (d l))*
          (bE (G:=G) (d l)*(r l h:Op (Fin (d l))) i j)))=
      ((d l:ℂ)/(Zaa G:ℂ))*(r l (g⁻¹*h):Op (Fin (d l))).trace:=by
    calc
      _=(star (bE (G:=G) (d l))*bE (G:=G) (d l))*
          (∑ i:Fin (d l),∑ j:Fin (d l),star ((r l g:Op (Fin (d l))) i j)*(r l h:Op (Fin (d l))) i j):=by
        rw [ZaM]
        apply Zaj rfl
        intro i hi
        rw [ZaM]
        apply Zaj rfl
        intro j hj
        ring
      _=_:=by
        rw [fourierNormalization_square,Kb,map_mul,ZbA,
          map_inv,← Zgb,ZcX,Zcv]
  simp only [hs]
  rw [aag]
  simp only [inv_mul_eq_one,Zbc]
lemma Ur {G L:Type} [Group G] [Fintype G] [Fintype L]
    (d:L → ℕ) (r:(l:L) → G →* Zab (Fin (d l)) ℂ)
    (aag:∀ g:G,(∑ l:L,((d l:ℂ)/(Zaa G:ℂ))*(r l g:Op (Fin (d l))).trace)=
      if g=1 then 1 else 0):Zaa (ds d)=Zaa G:=by
  have h1:=aag 1
  simp only [map_one,Zdl,Matrix.trace_one,Zan,if_true] at h1
  have hc:(Zaa G:ℂ)≠0:=Nat.cast_ne_zero.mpr ZdK
  have hs:(∑ l:L,(d l:ℂ)*(d l:ℂ))=(Zaa G:ℂ):=by
    calc
      _=(Zaa G:ℂ)*(∑ l:L,((d l:ℂ)/(Zaa G:ℂ))*(d l:ℂ)):=by
        rw [ZaM]
        apply Zaj rfl
        intro l hl
        field_simp
      _=_:=by rw [h1,mul_one]
  simp only [Zef,ZaL,Zan]
  exact_mod_cast hs
lemma zU {G L:Type} [Group G] [Fintype G] [Fintype L]
    (d:L → ℕ) (r:(l:L) → G →* Zab (Fin (d l)) ℂ)
    (aag:∀ g:G,(∑ l:L,((d l:ℂ)/(Zaa G:ℂ))*(r l g:Op (Fin (d l))).trace)=
      if g=1 then 1 else 0):
    eM d r*(eM d r)ᴴ=1:=
  (Matrix.mul_eq_one_comm_of_card_eq (ds d) G ℂ (Ur d r aag)).mpr
    (Ig d r aag)
open Matrix
open scoped Matrix ComplexConjugate
lemma BY {G:Type} [Group G] [Fintype G] (d:ℕ) (hd:0 < d):
    bE (G:=G) d≠0:=by
  unfold bE
  exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (div_pos (by exact_mod_cast hd)
    (by exact_mod_cast Fintype.card_pos)))
lemma yV {G L:Type} [Group G] [Fintype G] [Fintype L]
    (d:L → ℕ) (r:(l:L) → G →* Zab (Fin (d l)) ℂ)
    (aag:∀ g:G,(∑ l:L,((d l:ℂ)/(Zaa G:ℂ))*(r l g:Op (Fin (d l))).trace)=
      if g=1 then 1 else 0) (u v:ds d):
    (bE (G:=G) (d u.1)*star (bE (G:=G) (d v.1)))*
      (∑ g:G,(r u.1 g:Op (Fin (d u.1))) u.2.1 u.2.2*
        star ((r v.1 g:Op (Fin (d v.1))) v.2.1 v.2.2))=if u=v then 1 else 0:=by
  have h:=congrArg (fun M:Op (ds d)=> M u v) (zU d r aag)
  simp only [Zav,ZaH,eM,star_mul,Zbc] at h
  rw [ZaM]
  convert h using 1
  apply Zaj rfl
  intro g hg
  ring
lemma Em {G L:Type} [Group G] [Fintype G] [Fintype L]
    (d:L → ℕ) (r:(l:L) → G →* Zab (Fin (d l)) ℂ)
    (aag:∀ g:G,(∑ l:L,((d l:ℂ)/(Zaa G:ℂ))*(r l g:Op (Fin (d l))).trace)=
      if g=1 then 1 else 0) (p q:L) (hne:p≠q) (hp:0 < d p) (hq:0 < d q)
    (i j:Fin (d p)) (k l:Fin (d q)):
    (∑ g:G,(r p g:Op (Fin (d p))) i j*star ((r q g:Op (Fin (d q))) k l))=0:=by
  have h:=yV d r aag ⟨p,(i,j)⟩ ⟨q,(k,l)⟩
  have abq:(⟨p,(i,j)⟩:ds d)≠⟨q,(k,l)⟩:=fun he=> hne (congrArg ZcI he)
  rw [if_neg abq] at h
  exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (BY (G:=G) _ hp)
    (star_ne_zero.mpr (BY (G:=G) _ hq)))
lemma Fe {G L:Type} [Group G] [Fintype G] [Fintype L]
    (d:L → ℕ) (r:(l:L) → G →* Zab (Fin (d l)) ℂ)
    (aag:∀ g:G,(∑ l:L,((d l:ℂ)/(Zaa G:ℂ))*(r l g:Op (Fin (d l))).trace)=
      if g=1 then 1 else 0) (p:L) (hp:0 < d p) (i j k l:Fin (d p)):
    (Zaa G:ℂ)⁻¹*(∑ g:G,(r p g:Op (Fin (d p))) i j*star ((r p g:Op (Fin (d p))) k l))=
      ((if i=k ∧ j=l then (1:ℂ) else 0)/(d p:ℂ)):=by
  have h:=yV d r aag ⟨p,(i,j)⟩ ⟨p,(k,l)⟩
  have abq:(⟨p,(i,j)⟩:ds d)=⟨p,(k,l)⟩ ↔ i=k ∧ j=l:=by simp only [Sigma.mk.inj_iff,heq_eq_eq,ZbM,true_and]
  simp only [abq,mul_comm (bE (G:=G) (d p)),fourierNormalization_square] at h
  have hd:(d p:ℂ)≠0:=Nat.cast_ne_zero.mpr (ZcG hp)
  apply (eq_div_iff hd).mpr
  calc
    _=((d p:ℂ)/(Zaa G:ℂ))*
      (∑ g:G,(r p g:Op (Fin (d p))) i j*star ((r p g:Op (Fin (d p))) k l)):=by ring
    _=_:=h
end
section
open Matrix
open scoped Matrix ComplexConjugate
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
lemma yT (n:ℕ) (g:Zae (Fin n)):
    (∑ lam:Shape n,((spechtDim lam:ℂ)/(Zaa (Zae (Fin n)):ℂ))*
      (aX lam g:Op (Fin (spechtDim lam))).trace)=if g=1 then 1 else 0:=by
  simp only [youngFiniteUnitary_trace,Zea,Zan]
  have h:=Ag g⁻¹
  simpa only [inv_inv,inv_eq_one] using h
end
section
open Matrix
open scoped Matrix ComplexConjugate
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
lemma w8 (n:ℕ) (g:Zae (Fin n)):
    (∑ lam:Shape n,((spechtDim lam:ℂ)/(Zaa (Zae (Fin n)):ℂ))*
      (aX lam g:Op (Fin (spechtDim lam))).trace)=
      @ite ℂ (g=1) (Zdu _ g 1) 1 0:=by
  have h:=yT n g
  by_cases hg:g=1
  · simpa only [if_pos hg] using h
  · simpa only [if_neg hg] using h
lemma JI (n:ℕ):b0 n*(b0 n)ᴴ=1:=by
  have h:=zU (@spechtDim n) aX
    (w8 n)
  ext i j
  have he:=congrArg (fun M:Op (ds (@spechtDim n))=> M i j) h
  by_cases hij:i=j
  · simpa only [b0,Zbc,if_pos hij] using he
  · simpa only [b0,Zbc,if_neg hij] using he
lemma youngFiniteUnitary_entry {n:ℕ} (lam:Shape n) (g:Zae (Fin n)) (T U:SYT lam.val):
    (aX lam g:Op (Fin (spechtDim lam)))
      (aK lam T) (aK lam U)=
      (gP lam.val n lam.property.1 g (vT U)) T:=by
  change fx lam.val n lam.property.1 g
    ((aK lam).symm (aK lam T))
    ((aK lam).symm (aK lam U))=_
  rw [Zah,Zah,u_]
end
section
set_option maxHeartbeats 1000000
open Matrix
open scoped Matrix ComplexConjugate
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
lemma vT_to_basisColumn {lam:YoungDiagram} (T:SYT lam):
    (fun U=> vT T U)=ak T:=by
  funext U
  simp only [vT,Finsupp.single_apply,ak]
  by_cases h:T=U
  · subst U;simp
  · simp [h,Zbg h]
lemma LR {mu lam:YoungDiagram} (h:YoungEdge mu lam) (x:V mu):
    (fun U=> pC h x U)=aa (cW h)*ᵥ(fun T=> x T):=by
  induction x using Finsupp.induction_linear with
  | zero=>
    change (0:SYT lam → ℂ)=aa (cW h)*ᵥ(0:SYT mu → ℂ)
    rw [Matrix.mulVec_zero]
  | add x y hx hy=>
    change (fun U=> pC h (x+y) U)=_
    simp only [map_add,Finsupp.add_apply,ZeK]
    change ((fun U=> pC h x U)+(fun U=> pC h y U))=
      aa (cW h)*ᵥ((fun T=> x T)+(fun T=> y T))
    rw [ZeK,hx,hy]
  | single T z=>
    rw [show Finsupp.single T z=z • vT T by simp [vT],map_smul,sV]
    change z • (fun U=> vT (ba h T) U)=
      aa (cW h)*ᵥ(z • (fun U=> vT T U))
    rw [vT_to_basisColumn,vT_to_basisColumn,Zba,inclusionMatrix_mulVec_basisColumn]
    rfl
lemma M4 {lam:YoungDiagram} (n:ℕ) (hn:lam.cells.card=n)
    (g:Zae (Fin n)) (x:V lam):
    fx lam n hn g*ᵥ(fun T=> x T)=(fun T=> gP lam n hn g x T):=
  youngEndToMatrix_mulVec lam _ x
lemma LQ {n:ℕ} (mu:Shape n) (lam:Shape (n+1))
    (h:YoungEdge mu.val lam.val) (g:Zae (Fin n)):
    fx lam.val (n+1) lam.property.1
      (g.viaEmbedding (Zcl (Zch n)))*aa (cW h)=
      aa (cW h)*fx mu.val n mu.property.1 g:=by
  ext U T
  have he:=youngBranchEmbedding_intertwines mu.val lam.val h n mu.property.1 lam.property.1 g (vT T)
  have hv:=congrArg (fun x:V lam.val=> (fun V=> x V)) he
  rw [sV] at hv
  rw [LR] at hv
  rw [← M4 n mu.property.1,← M4 (n+1) lam.property.1,
    vT_to_basisColumn,vT_to_basisColumn] at hv
  have hc:=congrFun hv.symm U
  change (fx lam.val (n+1) lam.property.1
    (g.viaEmbedding (Zcl (Zch n)))*ᵥ
    ak (ba h T)) U=
      (aa (cW h)*ᵥ(fx mu.val n mu.property.1 g*ᵥbasisColumn T)) U at hc
  rw [matrix_mulVec_basisColumn,matrix_mulVec_basisColumn] at hc
  rw [wG]
  simpa only [ZaY,id_eq,cW,Zas,
    Zav,ZbH,dotProduct] using hc
end
section
open Matrix
open scoped Matrix ComplexConjugate
variable {L b:Type} {A:L → Type} [Fintype L] [Fintype b]
  [DecidableEq L] [DecidableEq b] [∀ l,Fintype (A l)] [∀ l,DecidableEq (A l)]
lemma partitionInclusion_complete (e:(Σ l,A l) ≃ b):
    (∑ l:L,aa (oH e l)*(aa (oH e l))ᴴ)=1:=by
  have hE:aa e.toEmbedding*(aa e.toEmbedding)ᴴ=1:=
    (Matrix.mul_eq_one_comm_of_equiv e.symm).mpr (a6 e.toEmbedding)
  ext x y
  have he:=congrArg (fun M:Op b=> M x y) hE
  have hx (l:L) (z:A l):aa (oH e l) x z=
      aa e.toEmbedding x ⟨l,z⟩:=rfl
  have hy (l:L) (z:A l):aa (oH e l) y z=
      aa e.toEmbedding y ⟨l,z⟩:=rfl
  simp only [ZbJ,Zav,ZaH,hx,hy]
  simpa only [Zav,ZaH,Zcz] using he
end
section
open Matrix
open scoped Matrix ComplexConjugate
lemma Xf {L b:Type} {A:L → Type}
    [Fintype L] [Fintype b] [DecidableEq b] [∀ l,Fintype (A l)]
    (J:(l:L) → Matrix b (A l) ℂ) (U V:Op b) (R:(l:L) → Op (A l))
    (aaS:(∑ l,J l*(J l)ᴴ)=1) (acg:∀ l,V*J l=J l*R l):
    (U*V).trace=∑ l:L,((J l)ᴴ*U*J l*R l).trace:=by
  calc
    _=((U*V)*(∑ l:L,J l*(J l)ᴴ)).trace:=by rw [aaS,ZaO]
    _=∑ l:L,((U*V)*(J l*(J l)ᴴ)).trace:=by rw [ZdB,Zfk]
    _=_:=by
      apply Zaj rfl
      intro l hl
      rw [← Zad (U*V) (J l) _,Zdg]
      simp only [Zad]
      rw [acg]
end
section
lemma lastTransversal_identity_iff {n:ℕ} (i j:Fin (n+1)) (h:Zae (Fin n)):
    (cK i)⁻¹*cK j*f5 n h=1 ↔ i=j ∧ h=1:=by
  constructor
  · intro he
    have ht:=congrArg (fun p:Zae (Fin (n+1))=> cK i*p) he
    simp only [← mul_assoc,mul_inv_cancel,one_mul,mul_one] at ht
    have hlast:=congrArg (fun p:Zae (Fin (n+1))=> p (Zal n)) ht
    simp only [Zfw,uk,uZ] at hlast
    have hij:i=j:=hlast.symm
    subst j
    have hh:f5 n h=1:=by
      simpa only [inv_mul_cancel,one_mul] using he
    have h1:h=1:=prefixPermutation_injective n (by simpa only [map_one] using hh)
    exact ⟨rfl,h1⟩
  · rintro ⟨rfl,rfl⟩
    simp only [map_one,mul_one,inv_mul_cancel]
end
section
set_option maxHeartbeats 1000000
open Matrix
open scoped Matrix ComplexConjugate
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
lemma youngFiniteBranch_intertwines {n:ℕ} (mu:Shape n) (lam:Shape (n+1))
    (h:YoungEdge mu.val lam.val) (g:Zae (Fin n)):
    (aX lam (f5 n g):Op (Fin (spechtDim lam)))*dn mu lam h=
      dn mu lam h*(aX mu g:Op (Fin (spechtDim mu))):=by
  have he:=congrArg (Zai (aK lam) (aK mu))
    (LQ mu lam h g)
  change Zai _ _ _*Zai _ _ _=Zai _ _ _*Zai _ _ _
  rw [el,el]
  exact he
lemma KI {n:ℕ} (lam:Shape (n+1)):
    (∑ mu:cO n lam.val,aa (cW mu.property)*
      (aa (cW mu.property))ᴴ)=1:=by
  have h:=partitionInclusion_complete (nV n lam.val lam.property.1)
  have he (mu:cO n lam.val):
      oH (nV n lam.val lam.property.1) mu=cW mu.property:=rfl
  simpa only [he] using h
lemma Nh {n:ℕ} (lam:Shape (n+1)):
    (∑ mu:cO n lam.val,dn mu.val lam mu.property*
      (dn mu.val lam mu.property)ᴴ)=1:=by
  simp only [dn,ZbK,el]
  have hs:(∑ mu:cO n lam.val,
      Zai (aK lam) (aK lam)
        (aa (cW mu.property)*(aa (cW mu.property))ᴴ))=
      Zai (aK lam) (aK lam)
        (∑ mu:cO n lam.val,aa (cW mu.property)*
          (aa (cW mu.property))ᴴ):=by
    ext i j
    simp only [ZbJ,ZbZ,ZaY]
  rw [hs,KI,q1]
lemma Sr {n:ℕ} (lam:Shape (n+1))
    (z:Zae (Fin (n+1))) (h:Zae (Fin n)):
    (aX lam (z*f5 n h):Op (Fin (spechtDim lam))).trace=
      ∑ mu:cO n lam.val,
        ((dn mu.val lam mu.property)ᴴ*
          (aX lam z:Op (Fin (spechtDim lam)))*dn mu.val lam mu.property*
            (aX mu.val h:Op (Fin (spechtDim mu.val)))).trace:=by
  rw [map_mul,ZbA]
  exact Xf (fun mu:cO n lam.val=> dn mu.val lam mu.property)
    _ _ (fun mu=> (aX mu.val h:Op (Fin (spechtDim mu.val))))
    (Nh lam) (fun mu=> youngFiniteBranch_intertwines mu.val lam mu.property h)
end
section
open Matrix
open scoped Matrix ComplexConjugate
lemma S0 {G:Type} [Group G] {n:ℕ}
    (r:G →* Zab (Fin n) ℂ) (g:G):
    (r g⁻¹:Op (Fin n))=(r g:Op (Fin n))ᴴ:=by
  rw [map_inv,← Zgb,ZcX,Zcv]
end
section
set_option maxHeartbeats 1000000
open Matrix
open scoped Matrix ComplexConjugate
lemma At {G:Type} [Fintype G] {n:ℕ}
    (R:G → Op (Fin n)) (X:Op (Fin n)) (w:G → ℂ):
    (∑ g:G,(X*R g).trace*w g)=
      ∑ i:Fin n,∑ j:Fin n,X i j*(∑ g:G,R g j i*w g):=by
  simp only [ZdA,Matrix.diag_apply,Zav]
  simp_rw [Zct]
  rw [ZbX]
  apply Zaj rfl
  intro i hi
  rw [ZbX]
  apply Zaj rfl
  intro j hj
  simp only [mul_assoc,← ZaM]
lemma Fd {G L:Type} [Group G] [Fintype G] [Fintype L]
    (d:L → ℕ) (r:(l:L) → G →* Zab (Fin (d l)) ℂ)
    (aag:∀ g:G,(∑ l:L,((d l:ℂ)/(Zaa G:ℂ))*(r l g:Op (Fin (d l))).trace)=
      if g=1 then 1 else 0) (p:L) (hp:0 < d p) (X:Op (Fin (d p))) (P Q:Fin (d p)):
    ((d p:ℂ)/(Zaa G:ℂ))*(∑ g:G,(X*(r p g:Op (Fin (d p)))).trace*
      (r p g⁻¹:Op (Fin (d p))) P Q)=X P Q:=by
  simp only [S0,ZaH]
  rw [At]
  rw [ZaM]
  have Lr (i j:Fin (d p)):((d p:ℂ)/(Zaa G:ℂ))*
      (∑ g:G,(r p g:Op (Fin (d p))) j i*star ((r p g:Op (Fin (d p))) Q P))=
        if j=Q ∧ i=P then (1:ℂ) else 0:=by
    have h:=Fe d r aag p hp j i Q P
    have hd:(d p:ℂ)≠0:=Nat.cast_ne_zero.mpr (ZcG hp)
    calc
      _=(d p:ℂ)*((Zaa G:ℂ)⁻¹*
        (∑ g:G,(r p g:Op (Fin (d p))) j i*star ((r p g:Op (Fin (d p))) Q P))):=by ring
      _=_:=by rw [h];field_simp
  calc
    _=∑ i:Fin (d p),∑ j:Fin (d p),X i j*
      (((d p:ℂ)/(Zaa G:ℂ))*(∑ g:G,(r p g:Op (Fin (d p))) j i*star ((r p g:Op (Fin (d p))) Q P))):=by
      apply Zaj rfl
      intro i hi
      rw [ZaM]
      apply Zaj rfl
      intro j hj
      ring
    _=_:=by
      simp only [Lr,mul_ite,mul_one,mul_zero,ite_and]
      simp
lemma El {G L:Type} [Group G] [Fintype G] [Fintype L]
    (d:L → ℕ) (r:(l:L) → G →* Zab (Fin (d l)) ℂ)
    (aag:∀ g:G,(∑ l:L,((d l:ℂ)/(Zaa G:ℂ))*(r l g:Op (Fin (d l))).trace)=
      if g=1 then 1 else 0) (p q:L) (hp:0 < d p) (hq:0 < d q) (hne:p≠q)
    (X:Op (Fin (d p))) (P Q:Fin (d q)):
    (∑ g:G,(X*(r p g:Op (Fin (d p)))).trace*(r q g⁻¹:Op (Fin (d q))) P Q)=0:=by
  simp only [S0,ZaH]
  rw [At]
  simp only [Em d r aag p q hne hp hq,
    mul_zero,Zbh]
end
section
set_option maxHeartbeats 1000000
open Matrix
open scoped Matrix ComplexConjugate
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
lemma Nf {n:ℕ} (lam:Shape n) (mu:Shape (n+1))
    (z:Zae (Fin (n+1))) (P Q:Fin (spechtDim lam)):
    ((spechtDim lam:ℂ)/(Zaa (Zae (Fin n)):ℂ))*
      (∑ h:Zae (Fin n),
        (aX mu (z*f5 n h):Op (Fin (spechtDim mu))).trace*
          (aX lam h⁻¹:Op (Fin (spechtDim lam))) P Q)=
      d9 lam mu z P Q:=by
  simp_rw [Sr,Zct]
  rw [ZbX,ZaM]
  let X (nu:cO n mu.val):Op (Fin (spechtDim nu.val)):=
    (dn nu.val mu nu.property)ᴴ*
      (aX mu z:Op (Fin (spechtDim mu)))*dn nu.val mu nu.property
  have hzero (nu:cO n mu.val) (hne:nu.val≠lam):
      ((spechtDim lam:ℂ)/(Zaa (Zae (Fin n)):ℂ))*
        (∑ h:Zae (Fin n),
          (X nu*(aX nu.val h:Op (Fin (spechtDim nu.val)))).trace*
            (aX lam h⁻¹:Op (Fin (spechtDim lam))) P Q)=0:=by
    rw [El (@spechtDim n) aX
      (w8 n) nu.val lam (qA nu.val)
      (qA lam) hne,mul_zero]
  by_cases Wo:YoungEdge lam.val mu.val
  · rw [d9,dif_pos Wo]
    let nu0:cO n mu.val:=⟨lam,Wo⟩
    rw [Zbw nu0]
    · exact Fd (@spechtDim n) aX
        (w8 n) lam (qA lam) (X nu0) P Q
    · intro nu hnu hne
      have hshape:nu.val≠lam:=by
        intro he
        apply hne
        exact ZaC he
      exact hzero nu hshape
    · simp
  · rw [d9,dif_neg Wo,ZeE]
    apply ZcW
    intro nu hnu
    have hshape:nu.val≠lam:=by
      intro he
      exact Wo (by simpa only [he] using nu.property)
    exact hzero nu hshape
end
section
set_option maxHeartbeats 1000000
open Matrix
open scoped Matrix ComplexConjugate
lemma KH (n:ℕ) (g:Zae (Fin n)):
    (∑ lam:Shape n,(spechtDim lam:ℂ)*(aX lam g:Op (Fin (spechtDim lam))).trace)=
      if g=1 then (Zaa (Zae (Fin n)):ℂ) else 0:=by
  have h:=yT n g
  have hc:(Zaa (Zae (Fin n)):ℂ)≠0:=Nat.cast_ne_zero.mpr ZdK
  calc
    _=(Zaa (Zae (Fin n)):ℂ)*
        (∑ lam:Shape n,((spechtDim lam:ℂ)/(Zaa (Zae (Fin n)):ℂ))*
          (aX lam g:Op (Fin (spechtDim lam))).trace):=by
      rw [ZaM]
      apply Zaj rfl
      intro lam aaX
      field_simp
    _=_:=by rw [h];split_ifs <;> simp
lemma YV {n:ℕ} (lam:Shape n) (i j:Fin (n+1)) (P Q:Fin (spechtDim lam)):
    (∑ mu:Shape (n+1),(spechtDim mu:ℂ)*
      d9 lam mu ((cK i)⁻¹*cK j) P Q)=
      (((n+1:ℕ)*(spechtDim lam:ℕ):ℕ):ℂ)*(if i=j then (1:Op (Fin (spechtDim lam))) P Q else 0):=by
  let z:=(cK i)⁻¹*cK j
  let a:ℂ:=(spechtDim lam:ℂ)/(Zaa (Zae (Fin n)):ℂ)
  have aa0 (mu:Shape (n+1)):
      d9 lam mu z P Q=a*
        (∑ h:Zae (Fin n),
          (aX mu (z*f5 n h):Op (Fin (spechtDim mu))).trace*
            (aX lam h⁻¹:Op (Fin (spechtDim lam))) P Q):=
    (Nf lam mu z P Q).symm
  change (∑ mu:Shape (n+1),(spechtDim mu:ℂ)*d9 lam mu z P Q)=_
  simp_rw [aa0]
  simp only [ZaM,mul_assoc]
  rw [ZbX]
  have hs:(∑ h:Zae (Fin n),∑ mu:Shape (n+1),(spechtDim mu:ℂ)*
      (a*((aX mu (z*f5 n h):Op (Fin (spechtDim mu))).trace*
        (aX lam h⁻¹:Op (Fin (spechtDim lam))) P Q)))=
      a*(∑ h:Zae (Fin n),
        (∑ mu:Shape (n+1),(spechtDim mu:ℂ)*
          (aX mu (z*f5 n h):Op (Fin (spechtDim mu))).trace)*
            (aX lam h⁻¹:Op (Fin (spechtDim lam))) P Q):=by
    rw [ZaM]
    apply Zaj rfl
    intro h hh
    rw [Zct,ZaM]
    apply Zaj rfl
    intro mu hmu
    ring
  rw [hs]
  simp only [KH]
  have hc (h:Zae (Fin n)):z*f5 n h=1 ↔ i=j ∧ h=1:=
    lastTransversal_identity_iff i j h
  simp only [hc]
  by_cases hij:i=j
  · simp only [hij,true_and,ite_mul,zero_mul,Zcg,Zat,if_true,
      inv_one,map_one,Zdl]
    have abF:a*(Zaa (Zae (Fin (n+1))):ℂ)=
        (((n+1:ℕ)*(spechtDim lam:ℕ):ℕ):ℂ):=by
      have hn:(n.factorial:ℂ)≠0:=Nat.cast_ne_zero.mpr (ZdZ n)
      simp only [a,Zea,Zan,Zfn,Zdn,Zcw,Zcx]
      field_simp
    rw [← mul_assoc,abF]
  · simp only [hij,false_and,if_false,zero_mul,Zbh,mul_zero]
end
section
open Matrix
open scoped Matrix ComplexConjugate
lemma VE {a b:Type} [Fintype b] (c:ℂ) (A B:Matrix b a ℂ) (i j:a):
    (∑ k:b,star (c*A k i)*(c*B k j))=(star c*c)*(Aᴴ*B) i j:=by
  rw [Zav,ZaM]
  apply Zaj rfl
  intro k hk
  rw [ZaH,star_mul]
  ring
lemma NK {G a b:Type} [Group G] [Fintype a] [Fintype b]
    [DecidableEq b] (r:G →* Zab b ℂ) (J:Matrix b a ℂ) (g h:G):
    ((r g:Op b)*J)ᴴ*((r h:Op b)*J)=Jᴴ*(r (g⁻¹*h):Op b)*J:=by
  simp only [ZaN,map_mul,ZbA,map_inv,← Zgb,
    ZcX,Zcv,Zad]
end
section
set_option maxHeartbeats 1000000
open Matrix
open scoped Matrix ComplexConjugate
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
lemma Gh {n:ℕ} (lam:Shape n)
    (z:Zae (Fin (n+1))) (P Q:Fin (spechtDim lam)):
    (∑ mu:jg n lam,(spechtDim mu.val:ℂ)*d9 lam mu.val z P Q)=
      ∑ mu:Shape (n+1),(spechtDim mu:ℂ)*d9 lam mu z P Q:=by
  let f:Shape (n+1) → ℂ:=fun mu=> (spechtDim mu:ℂ)*d9 lam mu z P Q
  let S:=Finset.univ.filter (fun mu:Shape (n+1)=> YoungEdge lam.val mu.val)
  have he:∑ mu ∈ S,f mu=∑ mu:Shape (n+1),f mu:=by
    apply Zfp (Finset.filter_subset _ _)
    intro mu hmu hnot
    have hn:¬YoungEdge lam.val mu.val:=by
      simpa only [S,ZdF,Zat,true_and] using hnot
    simp only [f,d9,dif_neg hn,ZeE,mul_zero]
  have hs:=ZeG (F:=(inferInstance:Fintype (jg n lam))) S
    (by intro mu;simp only [S,ZdF,Zat,true_and]) f
  exact hs.symm.trans he
lemma JH {n:ℕ} (lam:Shape n) (mu:jg n lam)
    (i j:Fin (n+1)) (P Q:Fin (spechtDim lam)):
    (∑ K:Fin (spechtDim mu.val),star (b1 lam ⟨mu,K⟩ (i,P))*
      b1 lam ⟨mu,K⟩ (j,Q))=
      ((spechtDim mu.val:ℂ)/(((n+1)*spechtDim lam:ℕ):ℂ))*
        d9 lam mu.val ((cK i)⁻¹*cK j) P Q:=by
  dsimp only [b1]
  rw [VE (bE (G:=Fin ((n+1)*spechtDim lam)) (spechtDim mu.val))
    ((aX mu.val (cK i):Op (Fin (spechtDim mu.val)))*dn lam mu.val mu.property)
    ((aX mu.val (cK j):Op (Fin (spechtDim mu.val)))*dn lam mu.val mu.property) P Q,
    fourierNormalization_square,Zan,NK,d9,dif_pos mu.property]
lemma youngInductionMatrix_right_unitary {n:ℕ} (lam:Shape n):
    (b1 lam)ᴴ*b1 lam=1:=by
  ext ⟨i,P⟩ ⟨j,Q⟩
  simp only [Zav,ZaH,Zcz,JH]
  let D:ℂ:=(((n+1)*spechtDim lam:ℕ):ℂ)
  have hD:D≠0:=Nat.cast_ne_zero.mpr (ZcG (Nat.mul_pos (by omega) (qA lam)))
  have hs:(∑ mu:jg n lam,((spechtDim mu.val:ℂ)/D)*
      d9 lam mu.val ((cK i)⁻¹*cK j) P Q)=
      (∑ mu:jg n lam,(spechtDim mu.val:ℂ)*
        d9 lam mu.val ((cK i)⁻¹*cK j) P Q)/D:=by
    rw [Zeb]
    apply Zaj rfl
    intro mu hmu
    ring
  rw [hs,Gh,YV]
  change (D*(if i=j then (1:Op (Fin (spechtDim lam))) P Q else 0))/D=(1:Op (Fin (n+1)×Fin (spechtDim lam))) (i,P) (j,Q)
  rw [mul_div_cancel_left₀ _ hD]
  simp only [Zbc,ZbM]
  split_ifs <;> simp_all
end
section
open Matrix
open scoped Matrix ComplexConjugate
lemma reindex_inclusion {a b a' b':Type} (ea:a ≃ a') (eb:b ≃ b') (e:a ↪ b):
    Zai eb ea (aa e)=
      aa ((ea.symm.toEmbedding.trans e).trans eb.toEmbedding):=by
  ext y x
  simp only [ZbZ,ZaY,aa,
    Zbz,ZbB]
  by_cases h:eb.symm y=e (ea.symm x)
  · have h':y=eb (e (ea.symm x)):=eb.symm_apply_eq.mp h
    simp only [if_pos h,if_pos h']
  · have h':y≠eb (e (ea.symm x)):=fun he=> h (eb.symm_apply_eq.mpr he)
    simp only [if_neg h,if_neg h']
end
section
open Matrix
open scoped Matrix ComplexConjugate
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
lemma zn {n:ℕ} (lam:Shape n) (mu:Shape (n+1))
    (h:YoungEdge lam.val mu.val):
    dn lam mu h=aa (bT lam mu h):=
  reindex_inclusion (aK lam) (aK mu) (cW h)
lemma DS {n:ℕ} (lam:Shape n) (mu:Shape (n+1))
    (h:YoungEdge lam.val mu.val) (T:SYT lam.val):
    bT lam mu h (aK lam T)=
      aK mu (ba h T):=by
  simp only [bT,Zbz,ZbB,
    Zah,cW,Zas]
lemma Ha {n:ℕ} (lam:Shape n) (mu:jg n lam)
    (i:Fin (n+1)) (T:SYT lam.val) (U:SYT mu.val.val):
    b1 lam ⟨mu,aK mu.val U⟩ (i,aK lam T)=
      (Zac ((spechtDim mu.val:ℝ)/(((n+1)*spechtDim lam:ℕ):ℝ)):ℂ)*
        (gP mu.val.val (n+1) mu.val.property.1 (cK i)
          (vT (ba mu.property T))) U:=by
  dsimp only [b1]
  rw [zn,wG]
  simp only [ZaY,id_eq,DS,
    youngFiniteUnitary_entry,bE,Zan]
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
lemma rectangular_coisometry_of_card_eq {a b:Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (T:Matrix b a ℂ) (hT:Tᴴ*T=1) (hc:Zaa a=Zaa b):T*Tᴴ=1:=by
  let e:a ≃ b:=Fintype.equivOfCardEq hc
  let R:Op b:=Zai (ZaB b) e T
  have hR:Rᴴ*R=1:=by
    change (Zai (ZaB b) e T)ᴴ * Zai (ZaB b) e T=1
    rw [ZbK,el,hT,q1]
  have hR':R*Rᴴ=1:=(mul_eq_one_comm).mp hR
  change Zai (ZaB b) e T * (Zai (ZaB b) e T)ᴴ=1 at hR'
  rw [ZbK,el] at hR'
  exact hR'
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
lemma Jf (n d:ℕ) (g:Zae (Fin n)):
    (c8 n d g:Op (Fin (iC n d)))=
      Zai (Zaf (Word n d)) (Zaf (Word n d))
        (Zcp d n g):=rfl
lemma ZP {a b:Type} [Fintype a] [Fintype b] (e:a ≃ b) (A:Op a):
    (Zai e e A).trace=A.trace:=by
  change (∑ i:b,A (e.symm i) (e.symm i))=∑ i:a,A i i
  exact e.symm.sum_comp (fun i=> A i i)
lemma Yj (n d:ℕ) (g:Zae (Fin n)):
    (c8 n d g:Op (Fin (iC n d))).trace=
      (Zcp d n g).trace:=by
  rw [Jf,ZP]
lemma PW {n d:ℕ} (hn:0 < n) (κ:SpechtModel n)
    (lam:Shape n) (aaX:height lam ≤ d):
    kr (κ.action lam) (c8 n d)=weylDim d lam:=by
  have hdim:=q9 (κ.action lam) (c8 n d)
  simp only [Zea,Zan,Yj,nN] at hdim
  have htr:=(ZeD (shapeAt lam aaX)).2.2.2.2.2.2.2 1
  rw [tensorPermutation_one,ZaF] at htr
  have he:ZaR (shapeAt lam aaX) 1=
      ZaR lam 1:=rfl
  rw [he,UH κ] at htr
  have adN:(ZcT (shapeAt lam aaX)).trace=
      (weylDim d lam:ℂ) * (spechtDim lam:ℂ):=by
    simpa only [weylDim,dif_pos aaX] using htr
  have hraw:(ZcT (shapeAt lam aaX)).trace=
      (spechtDim lam:ℂ) * (kr (κ.action lam) (c8 n d):ℂ):=by
    rw [hdim]
    simp only [ZcT,Zfa,Zfk,smul_eq_mul]
    have hcast:Module.finrank ℂ (QAlgorithms.Schur.spechtSpace (shapeAt lam aaX))=spechtDim lam:=rfl
    rw [hcast]
    simp only [div_eq_mul_inv,ZaM]
    apply Zaj rfl
    intro g _
    have hg:ZaR (shapeAt lam aaX) g⁻¹=
        ZaR lam g⁻¹:=rfl
    rw [hg]
    ring
  have hsp:(spechtDim lam:ℂ) ≠ 0:=Nat.cast_ne_zero.mpr
    (ZcG (y6 hn κ lam))
  have h:=hraw.symm.trans adN
  rw [mul_comm (weylDim d lam:ℂ)] at h
  exact_mod_cast mul_left_cancel₀ hsp h
lemma Y0 {n d:ℕ} (lam:Zfx d n):
    ∃ mu:Shape n,mu.val=lam.val:=by
  exact ⟨⟨lam.val,lam.property.1,(oK lam.val 0).trans_eq lam.property.1⟩,rfl⟩
lemma N9 {n d:ℕ} (hn:0 < n) (κ:SpechtModel n)
    (lam mu:Shape n) (hmu:height mu ≤ d)
    (T:Matrix (Fin (iC n d)) (Fin (spechtDim lam)) ℂ)
    (hT:∀ g,T * (κ.action lam g:Op (Fin (spechtDim lam)))=
      (c8 n d g:Op (Fin (iC n d))) * T):
    Zai (Zaf (Word n d)) (Zaf (Word n d))
      (ZcT (shapeAt mu hmu)) * T=if mu=lam then T else 0:=by
  let e:=Zaf (Word n d)
  have he:Zai e e (ZcT (shapeAt mu hmu))=
      ((spechtDim mu:ℂ) / (n.factorial:ℂ)) • ∑ g:Zae (Fin n),
        ZaR mu g⁻¹ •
          (c8 n d g:Op (Fin (iC n d))):=by
    change n_ e (ZcT (shapeAt mu hmu))=_
    change n_ e (((spechtDim mu:ℂ) / (n.factorial:ℂ)) •
      ∑ g:Zae (Fin n),ZaR mu g⁻¹ •
        Zcp d n g)=_
    simp only [map_smul,map_sum]
    rfl
  rw [he]
  have hh:(((spechtDim mu:ℂ) / (n.factorial:ℂ)) • ∑ g:Zae (Fin n),
      ZaR mu g⁻¹ •
        (c8 n d g:Op (Fin (iC n d)))) * T=
      T * (((spechtDim mu:ℂ) / (n.factorial:ℂ)) • ∑ g:Zae (Fin n),
        ZaR mu g⁻¹ • (κ.action lam g:Op (Fin (spechtDim lam)))):=by
    simp only [ZeC,ZdC,ZeL,ZdB]
    congr 1
    apply Zaj rfl
    intro g _
    rw [hT]
  rw [hh,J1 hn κ mu lam]
  split_ifs <;> simp
lemma Rh {n d:ℕ} (hn:0 < n) (hd:1 ≤ d) (κ:SpechtModel n)
    (lam:Shape n) (aaX:¬height lam ≤ d):
    kr (κ.action lam) (c8 n d)=0:=by
  have hzero:∀ x:vs (κ.action lam) (c8 n d),x=0:=by
    intro x
    let T:=vz (spechtDim lam) (iC n d) x.val
    have hT:=x.property
    haveI:Nonempty (Zfx d n):=
      ⟨⟨vk n,(wq n).property.1,(WK n).trans hd⟩⟩
    let mu0:=Classical.choice (inferInstance:Nonempty (Zfx d n))
    have hp:=(ZeD mu0).2.2.2.2.1
    have he:=congrArg (n_ (Zaf (Word n d))) hp
    simp only [map_sum,map_one] at he
    have aai (mu:Zfx d n):
        n_ (Zaf (Word n d)) (ZcT mu) * T=0:=by
      obtain ⟨s,hs⟩:=Y0 mu
      have wY:height s ≤ d:=by simpa only [height,hs] using mu.property.2
      have hsm:shapeAt s wY=mu:=ZaC hs
      have hne:s ≠ lam:=by intro h; subst s; exact aaX wY
      have h:=N9 hn κ lam s wY T hT
      rw [hsm,if_neg hne] at h
      exact h
    have hmul:=congrArg (fun P:Op (Fin (iC n d))=> P*T) he
    simp only [ZeL,aai,Zbh,ZaF] at hmul
    apply ZaC
    apply (vz (spechtDim lam) (iC n d)).injective
    simpa only [Submodule.coe_zero,map_zero] using hmul.symm
  haveI:Subsingleton (vs (κ.action lam) (c8 n d)):=
    ⟨fun x y=> (hzero x).trans (hzero y).symm⟩
  exact Module.finrank_zero_of_subsingleton
lemma L5 {n d:ℕ} (hn:0 < n) (hd:1 ≤ d) (κ:SpechtModel n)
    (lam:Shape n):
    kr (κ.action lam) (c8 n d)=weylDim d lam:=by
  by_cases h:height lam ≤ d
  · exact PW hn κ lam h
  · rw [Rh hn hd κ lam h]
    simp [weylDim,h]
end
section
lemma M7 (n:ℕ) (g:Zae (Fin (n+1))):
    ((bY n).symm g).1=g (Zal n):=by
  have he:=congrArg (fun p:Zae (Fin (n+1))=> p (Zal n)) ((bY n).apply_symm_apply g)
  simpa only [bY,Equiv.ofBijective_apply,mc,Zfw,
    uk,uZ] using he
lemma V_ (n:ℕ) (g:Zae (Fin (n+1))):
    f5 n ((bY n).symm g).2=
      (cK (g (Zal n)))⁻¹*g:=by
  have he:=(bY n).apply_symm_apply g
  change cK ((bY n).symm g).1*f5 n ((bY n).symm g).2=g at he
  rw [M7] at he
  exact (eq_inv_mul_iff_mul_eq).mpr he
end
section
end
section
namespace HookContent
end HookContent
end
section
namespace HookContent
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
end HookContent
end
section
namespace BooleanPrograms
attribute [-simp] bool_false bool_true
end BooleanPrograms
end
section
namespace HookContent
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
end HookContent
end
section
namespace HookContent
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
end HookContent
end
section
namespace BooleanPrograms
attribute [-simp] bool_false bool_true
end BooleanPrograms
end
section
namespace HookContent
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
end HookContent
end
section
namespace HookContent
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
end HookContent
end
section
namespace BooleanPrograms
attribute [-simp] bool_false bool_true
end BooleanPrograms
end
section
namespace HookContent
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
end HookContent
end
section
namespace HookContent
end HookContent
end
section
namespace BooleanPrograms
end BooleanPrograms
end
section
namespace HookContent
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
end HookContent
end
section
namespace HookContent
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
end HookContent
end
section
namespace HookContent
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
end HookContent
end
section
namespace HookContent
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
end HookContent
end
section
namespace HookContent
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
end HookContent
end
section
namespace HookContent
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
end HookContent
end
section
namespace HookContent
open BooleanPrograms
end HookContent
end
section
namespace HookContent
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
end HookContent
end
section
namespace HookContent
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
end HookContent
namespace HookContent
open BooleanPrograms
end HookContent
end
section
open Matrix
open scoped ComplexConjugate
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
end
section
open Matrix
open BooleanPrograms
end
section
end
section
end
section
open Matrix
open scoped Matrix ComplexConjugate ComplexOrder
end
section
open Matrix
open scoped Matrix ComplexConjugate ENNReal
end
section
open Matrix
open scoped Matrix ComplexConjugate ENNReal
end
section
open Matrix
end
section
end
section
end
section
end
section
end
section
open Matrix
end
section
open Matrix
open scoped ENNReal
end
section
end
section
open Matrix
open scoped ENNReal
end
section
namespace HookContent
attribute [local instance] RandomDimReduction.Channel.HookContent.staticSlotsGridDecEq
end HookContent
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise ENNReal
end
section
end
section
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
end
section
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
end
section
end
section
open Matrix
end
section
open Matrix
open scoped Matrix ComplexConjugate
lemma Jx {a b:ℕ} (x y:Bits (a+b)):
    (fun t:aS (ig a b)=> x t.val)=(fun t:aS (ig a b)=> y t.val) ↔
      (fun i:Fin a=> x (i.castAdd b))=(fun i:Fin a=> y (i.castAdd b)):=by
  constructor
  · intro h
    funext i
    have hi:∀ j:Fin b,ig a b j≠i.castAdd b:=by
      intro j he
      have hv:=congrArg ZaV he
      change a+j.val=i.val at hv
      omega
    exact congrFun h ⟨i.castAdd b,hi⟩
  · intro h
    funext t
    have ht:t.val.val < a:=by
      by_contra hh
      have ha:a ≤ t.val.val:=by omega
      let j:Fin b:=⟨t.val.val-a,by have:=t.val.isLt;omega⟩
      apply t.property j
      apply Zak
      change a+(t.val.val-a)=t.val.val
      omega
    have he:(⟨t.val.val,ht⟩:Fin a).castAdd b=t.val:=Zak rfl
    simpa only [he] using congrFun h ⟨t.val.val,ht⟩
lemma IQ {a b:ℕ} (U:Zab (Bits b) ℂ):
    a3 (fun _:Bits a=> U)=c6 (ig a b) U:=by
  apply ZaC
  ext x y
  change (a3 (fun _:Bits a=> U):Op (Bits (a+b))) x y=
    aP (ig a b) (U:Op (Bits b)) x y
  rw [wP,jb]
  by_cases hx:(fun i:Fin a=> x (i.castAdd b))=(fun i:Fin a=> y (i.castAdd b))
  · have he:=(Jx (a:=a) (b:=b) x y).mpr hx
    simp only [if_pos hx,if_pos he]
    rfl
  · have he:¬(fun t:aS (ig a b)=> x t.val)=(fun t:aS (ig a b)=> y t.val):=
      fun h=> hx ((Jx x y).mp h)
    simp only [if_neg hx,if_neg he]
lemma suffixLift_preparation_column {a b:ℕ} {t:Type} [Fintype t]
    (U:Zab (Bits b) ℂ) (z:Bits a) (x:Bits b)
    (c:t → ℂ) (y:t → Bits b)
    (h:(U:Op (Bits b))*ᵥbasisColumn x=∑ j,c j • ak (y j)):
    (c6 (ig a b) U:Op (Bits (a+b)))*ᵥbasisColumn (ag z x)=
      ∑ j,c j • ak (ag z (y j)):=by
  rw [← IQ]
  exact wV (fun _:Bits a=> U) z x c y h
end
section
open Matrix
open scoped Matrix ComplexConjugate
end
section
set_option maxHeartbeats 400000
open Matrix
open scoped Matrix ComplexConjugate
lemma flagControlledUnitary_fiber {n:ℕ} (U:Zab (Bits n) ℂ) (b:Bool):
    (aO U:Op (Bits (1+n)))*aa (ag (b:=n) (fun _:Fin 1=> b))=
      aa (ag (b:=n) (fun _:Fin 1=> b))*
        (if b then (U:Op (Bits n)) else 1):=by
  have he:=xD
    (fun z:Bits 1=> if z 0 then U else 1) (fun _:Fin 1=> b)
  cases b
  · simp only [Zbf,if_false] at he ⊢
    change (aO U:Op (Bits (1+n)))*aa (ag (b:=n) (fun _:Fin 1=> false))=
      aa (ag (b:=n) (fun _:Fin 1=> false))*(1:Op (Bits n))
    convert he using 1 <;> rfl
  · simp only [if_true] at he ⊢
    convert he using 1 <;> rfl
end
section
set_option maxHeartbeats 400000
open Matrix
open scoped Matrix ComplexConjugate
end
section
open Matrix
open scoped Matrix ComplexConjugate
end
section
set_option maxHeartbeats 400000
open Matrix
open scoped Matrix ComplexConjugate
end
section
open Matrix
open scoped Matrix ComplexConjugate
end
section
open Matrix
open scoped Matrix ComplexConjugate
end
section
open Matrix
open scoped Matrix ComplexConjugate ENNReal
end
section
open Matrix
open scoped Matrix ComplexConjugate
open QAlgorithms.Papers.Independent.Renew46.P26
lemma W4 {n:ℕ} (lam:Shape n) (c:cV lam):
    dG (eu lam c).property=(c.val.1.val,c.val.2.val):=by
  have hh:=(iA (eu lam c).property).1
  have hn:=(iA (eu lam c).property).2
  change dG (eu lam c).property∈insert (c.val.1.val,c.val.2.val) lam.val.cells at hh
  exact (Finset.mem_insert.mp hh).resolve_right hn
lemma Bj {n q:ℕ} (lam:Shape n) (hq:n+1 < 2^q):
    (nS (n+1) q (by omega):Op (Bits (a2 (n+1) q)))*ᵥ
      ak (eN (al (diagramHookGrid (n+1) lam.val)) (fun _=> false)
        (al (diagramHookGrid (n+1) lam.val)) (fun _:Fin (q+q)=> false))=
      ∑ c:cV lam,
        (Zac ((spechtDim (a8 lam c):ℝ)/((n+1:ℕ)*(spechtDim lam:ℝ))):ℂ) •
          ak (eN (al (diagramHookGrid (n+1) lam.val)) (fun _=> false)
            (al (diagramHookGrid (n+1) (a8 lam c).val))
            (eh q (dG (eu lam c).property))):=by
  rw [JQ lam hq]
  apply Zaj rfl
  intro c _
  rw [TH (by omega) hq,W4]
  rfl
end
section
open Matrix
open scoped Matrix ComplexConjugate
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
lemma Ri {n q:ℕ} (lam:Shape n) (T:SYT lam.val) (hq:n+1 < 2^q):
    (i2 n q:Op (Bits (cw n q)))*ᵥbasisColumn (sE q lam T)=
      ∑ c:cV lam,
        (Zac ((spechtDim (a8 lam c):ℝ)/((n+1:ℕ)*(spechtDim lam:ℝ))):ℂ) •
          ak (vB q lam c T):=by
  apply suffixLift_preparation_column
  apply wV
  exact Bj lam hq
end
section
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
lemma VK {n q:ℕ} (T:YoungTableau (n+1)) (U:YoungTableau n) (c:ℕ×ℕ)
    (hp:∀ i,T.val i.castSucc=U.val i) (hl:T.val (Zal n)=c)
    (j:Fin (n*(q+q)+(q+q))):
    bb q T (ZaI (by ring:n*(q+q)+(q+q)=(n+1)*(q+q)) j)=
      Zao (bb q U) (eh q c) j:=by
  refine Zao (fun i=> ?_) (fun t=> ?_) j
  · obtain ⟨⟨i,t⟩,rfl⟩:=(finProdFinEquiv:Fin n×Fin (q+q) ≃ _).surjective i
    have he:ZaI (by ring:n*(q+q)+(q+q)=(n+1)*(q+q))
        ((finProdFinEquiv (i,t)).castAdd (q+q))=finProdFinEquiv (i.castSucc,t):=by
      apply Zak
      simp only [ZdL,Zei,finProdFinEquiv_apply_val,Zeq]
    rw [he,gT,hp,ZaS,gT]
  · have he:ZaI (by ring:n*(q+q)+(q+q)=(n+1)*(q+q))
        (t.natAdd (n*(q+q)))=finProdFinEquiv (Zal n,t):=by
      apply Zak
      simp only [ZdL,Zdr,finProdFinEquiv_apply_val,Zdx]
      ring
    rw [he,gT,hl,ZaT]
lemma Qb {n q:ℕ} (lam:Shape n) (c:cV lam)
    (T:SYT lam.val) (j:Fin (n*(q+q)+(q+q))):
    bb q (dc (a8 lam c).property.1
      (ba (eu lam c).property T).val)
      (ZaI (by ring:n*(q+q)+(q+q)=(n+1)*(q+q)) j)=
      Zao (bb q (dc lam.property.1 T.val))
        (eh q (dG (eu lam c).property)) j:=by
  apply VK
  · intro i
    rw [jx,jx]
    exact rJ (eu lam c).property lam.property.1
      (a8 lam c).property.1 T i
  · rw [jx]
    have he:=p4 (eu lam c).property T
    refine Eq.trans ?_ he
    apply congrArg (fun i:Fin (a8 lam c).val.cells.card=>
      (ba (eu lam c).property T).val.val i)
    apply Zak
    simp only [ZdL,Zdx]
    exact lam.property.1.symm
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
lemma Gi (m:ℕ):
    (ie m:Op (Bits (4*qubits m)))*aa (ky m)=
      aa (ky m)*(vx m:Op (sB m)):=
  unitaryExtension_intertwines _ (a6 _) _
lemma involutionReflectionMatrix_column {a:Type} [Fintype a] [DecidableEq a]
    (p:a ≃ a) (c b:a → ℝ) (hb:∀ i,b (p i)=b i) (j:a):
    pR p c b*ᵥbasisColumn j=
      (c j:ℂ) • ak j+(b j:ℂ) • ak (p j):=by
  rw [matrix_mulVec_basisColumn]
  funext i
  simp only [pR,Matrix.add_apply,Matrix.diagonal_apply,Matrix.diagonal_mul,
    eo,Pi.add_apply,Zco,smul_eq_mul,ak]
  by_cases hij:i=j
  · subst i
    by_cases hip:j=p j
    · simp only [if_pos hip,ite_true,mul_one]
    · simp only [if_neg hip,ite_true,mul_zero,add_zero,mul_one]
  · by_cases hip:i=p j
    · subst i
      simp only [if_neg hij,if_pos rfl,mul_one,mul_zero,zero_add,hb]
    · simp only [if_neg hij,if_neg hip,mul_zero,add_zero]
lemma youngLocalUnitary_column (m:ℕ) (p:sB m):
    (vx m:Op (sB m))*ᵥbasisColumn p=
      (l6 p:ℂ) • ak p+
        (oR p:ℂ) • ak (j6 p):=
  involutionReflectionMatrix_column _ _ _ cellPairSine_partner p
lemma LO (m:ℕ) (p:sB m):
    (ie m:Op (Bits (4*qubits m)))*ᵥbasisColumn (ky m p)=
      (l6 p:ℂ) • ak (ky m p)+
        (oR p:ℂ) • ak (ky m (j6 p)):=by
  rw [← inclusionMatrix_mulVec_basisColumn (ky m) p,
    Zap,Gi,← Zap,
    youngLocalUnitary_column,ZeK,Zba,Zba,
    inclusionMatrix_mulVec_basisColumn,inclusionMatrix_mulVec_basisColumn]
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
lemma yM {n:ℕ} (i:Adjacent n) (a c:Fin 2):
    kg i (finProdFinEquiv (a,c))=
      finProdFinEquiv (ph i a,c):=by
  simp [kg,ZeN]
lemma KR {lam:YoungDiagram} (T:SYT lam) (i:Adjacent lam.cells.card)
    (j:Fin 4):nj T (kg i j)=
      uv (g0 T i) j:=by
  obtain ⟨⟨a,c⟩,rfl⟩:=(finProdFinEquiv:Fin 2×Fin 2 ≃ Fin 4).surjective j
  rw [yM]
  simp only [nj,Zah]
  fin_cases a <;> fin_cases c <;>
    norm_num [ph,uv,g0,finProdFinEquiv]
lemma EC {lam:YoungDiagram} (T:SYT lam)
    (i:Adjacent lam.cells.card) (j:Fin lam.cells.card) (hj:j ≠ i.val) (hj':j ≠ nextPosition i):
    oD (f8 i T) j=oD T j:=by
  by_cases h:lS T i
  · rw [qa i T h]
    have he:(sP T i h.1 h.2).val.val j=T.val.val j:=by
      rw [swapStandardTableau_apply,adjacentPerm,ZcY hj hj']
    apply ZaA <;> apply Zak
    · exact congrArg ZaU he
    · exact congrArg Zbb he
  · rw [si i T h]
lemma Fs {lam:YoungDiagram} (T:SYT lam)
    (i:Adjacent lam.cells.card) (j:Fin (lam.cells.card*2))
    (hj:∀ a,kg i a ≠ j):
    nj (f8 i T) j=nj T j:=by
  obtain ⟨⟨r,c⟩,rfl⟩:=(finProdFinEquiv:Fin lam.cells.card×Fin 2 ≃ _).surjective j
  have hr:r ≠ i.val:=by
    intro he
    apply hj (finProdFinEquiv ((0:Fin 2),c))
    rw [yM]
    simp [ph,he]
  have hr':r ≠ nextPosition i:=by
    intro he
    apply hj (finProdFinEquiv ((1:Fin 2),c))
    rw [yM]
    simp [ph,he]
  unfold nj
  simp only [Zah]
  rw [EC T i r hr hr']
end
section
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
lemma UL {n m:ℕ} (hm:n ≤ m) (p:sB n):
    sy (rC m hm p) ↔ sy p:=by
  have he (a b:Fin n):Zaz hm a=Zaz hm b ↔ a=b:=by
    constructor
    · intro h;exact Zak (congrArg (fun z:Fin m=> z.val) h)
    · exact congrArg (Zaz hm)
  change (Zaz hm p.1.1 ≠ Zaz hm p.2.1 ∧
    Zaz hm p.1.2 ≠ Zaz hm p.2.2 ∧ qY p ≠ 0) ↔ _
  constructor
  · rintro ⟨h1,h2,h3⟩
    exact ⟨fun hh=> h1 ((he _ _).mpr hh),fun hh=> h2 ((he _ _).mpr hh),h3⟩
  · rintro ⟨h1,h2,h3⟩
    exact ⟨fun hh=> h1 ((he _ _).mp hh),fun hh=> h2 ((he _ _).mp hh),h3⟩
lemma PH {n m:ℕ} (hm:n ≤ m) (p:sB n):
    l6 (rC m hm p)=l6 p:=by
  simp only [l6,UL,Uz]
  split_ifs <;> rfl
lemma YP {n m:ℕ} (hm:n ≤ m) (p:sB n):
    oR (rC m hm p)=oR p:=by
  simp only [oR,PH]
lemma Xe {n m:ℕ} (hm:n ≤ m) (p:sB n):
    j6 (rC m hm p)=rC m hm (j6 p):=by
  simp only [j6,UL]
  split <;> rfl
lemma tableauPairIn_cosine {lam:YoungDiagram} (m:ℕ) (hm:lam.cells.card ≤ m)
    (T:SYT lam) (i:Adjacent lam.cells.card):l6 (jW m hm T i)=gJ i T:=by
  rw [jW,PH,Hh]
lemma XX {lam:YoungDiagram} (m:ℕ) (hm:lam.cells.card ≤ m)
    (T:SYT lam) (i:Adjacent lam.cells.card):oR (jW m hm T i)=k3 i T:=by
  rw [jW,YP,VJ]
lemma VI {lam:YoungDiagram} (m:ℕ) (hm:lam.cells.card ≤ m)
    (T:SYT lam) (i:Adjacent lam.cells.card):
    j6 (jW m hm T i)=jW m hm (f8 i T) i:=by
  rw [jW,Xe,SB]
  rfl
lemma AI {n:ℕ} (q:ℕ) (i:Adjacent n) (a:Fin 4) (b:Fin q):
    fO q i (finProdFinEquiv (a,b))=finProdFinEquiv (kg i a,b):=by
  simp [fO,ZeN]
lemma UP {lam:YoungDiagram} (m:ℕ) (hm:lam.cells.card ≤ m)
    (T:SYT lam) (i:Adjacent lam.cells.card) (j:Fin 4):
    qy m hm T (kg i j)=uv (jW m hm T i) j:=by
  rw [qy,KR]
  fin_cases j <;> rfl
lemma zg {lam:YoungDiagram} (m:ℕ) (hm:lam.cells.card ≤ m)
    (T:SYT lam) (i:Adjacent lam.cells.card):
    (fun j=> dz lam m hm T (fO (qubits m) i j))=
      ky m (jW m hm T i):=by
  funext j
  obtain ⟨⟨a,b⟩,rfl⟩:=(finProdFinEquiv:Fin 4×Fin (qubits m) ≃ _).surjective j
  change encodedWord (qy m hm T) (fO (qubits m) i (finProdFinEquiv (a,b)))=
    encodedWord (uv (jW m hm T i)) (finProdFinEquiv (a,b))
  rw [AI,qo,qo,UP]
lemma EB {lam:YoungDiagram} (m:ℕ) (hm:lam.cells.card ≤ m)
    (T:SYT lam) (i:Adjacent lam.cells.card) (t:aS (fO (qubits m) i)):
    dz lam m hm (f8 i T) t.val=dz lam m hm T t.val:=by
  obtain ⟨⟨c,b⟩,he⟩:=(finProdFinEquiv:Fin (lam.cells.card*2)×Fin (qubits m) ≃ _).surjective t.val
  have hc:∀ a,kg i a ≠ c:=by
    intro a ha
    apply t.property (finProdFinEquiv (a,b))
    rw [AI,ha,he]
  change encodedWord (qy m hm (f8 i T)) t.val=
    encodedWord (qy m hm T) t.val
  rw [← he,qo,qo]
  simp only [qy,Fs T i c hc]
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
lemma WC {a:Type} [DecidableEq a] (x:a):
    ak x=Pi.single x (1:ℂ):=by
  funext y
  simp [ak,Pi.single_apply,eq_comm]
lemma Ng {lam:YoungDiagram} (i:Adjacent lam.cells.card) (T:SYT lam):
    dj i*ᵥbasisColumn T=
      (gJ i T:ℂ) • ak T+
        (k3 i T:ℂ) • ak (f8 i T):=by
  simp only [WC,youngOrthogonalMatrix_single]
lemma V8 {n v:ℕ} (e:Fin n ↪ Fin v) (A:Op (Bits n)) (x:Bits v):
    aP e A*ᵥbasisColumn x=
      aa (aJ e (fun t=> x t.val))*ᵥ
        (A*ᵥbasisColumn (fun i=> x (e i))):=by
  let env:aS e → Bool:=fun t=> x t.val
  let y:Bits n:=fun i=> x (e i)
  have hx:aJ e env y=x:=by
    apply (aU e).injective
    rw [aR]
    rfl
  calc
    _=aP e A*ᵥ(aa (aJ e env)*ᵥbasisColumn y):=by
      rw [inclusionMatrix_mulVec_basisColumn,hx]
    _=aa (aJ e env)*ᵥ(A*ᵥbasisColumn y):=by
      rw [Zap,liftWireMatrix_attach_intertwines,← Zap]
end
section
set_option maxHeartbeats 400000
open Matrix
open scoped Matrix ComplexConjugate
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
lemma Ov {lam:YoungDiagram} (m:ℕ) (hm:lam.cells.card ≤ m) (i:Adjacent lam.cells.card) (T:SYT lam):
    aP (fO (qubits m) i) (ie m)*ᵥ
      ak (dz lam m hm T)=
      (gJ i T:ℂ) • ak (dz lam m hm T)+
        (k3 i T:ℂ) • ak (dz lam m hm (f8 i T)):=by
  let e:=fO (qubits m) i
  let x:=dz lam m hm T
  let env:aS e → Bool:=fun t=> x t.val
  have hfirst:aJ e env (ky m (jW m hm T i))=x:=by
    apply (aU e).injective
    rw [aR]
    apply ZaA
    · exact (zg m hm T i).symm
    · rfl
  have hsecond:aJ e env (ky m (j6 (jW m hm T i)))=
      dz lam m hm (f8 i T):=by
    apply (aU e).injective
    rw [aR,VI]
    apply ZaA
    · exact (zg m hm (f8 i T) i).symm
    · funext t
      exact (EB m hm T i t).symm
  rw [V8,zg,LO,
    ZeK,Zba,Zba,
    inclusionMatrix_mulVec_basisColumn,inclusionMatrix_mulVec_basisColumn,
    tableauPairIn_cosine,XX]
  exact congrArg₂ (fun a b=> (gJ i T:ℂ) • ak a+
    (k3 i T:ℂ) • ak b) hfirst hsecond
lemma youngCapacityUnitary_intertwines {lam:YoungDiagram} (m:ℕ) (hm:lam.cells.card ≤ m) (i:Adjacent lam.cells.card):
    aP (fO (qubits m) i) (ie m)*
      aa (dz lam m hm)=
      aa (dz lam m hm)*dj i:=by
  ext x T
  have he:=Ov m hm i T
  rw [← inclusionMatrix_mulVec_basisColumn (dz lam m hm) T,
    Zap] at he
  simp only [inclusionMatrix_mulVec_basisColumn] at he
  have hr:aa (dz lam m hm)*ᵥ(dj i*ᵥbasisColumn T)=
      (gJ i T:ℂ) • ak (dz lam m hm T)+
        (k3 i T:ℂ) • ak (dz lam m hm (f8 i T)):=by
    rw [Ng,ZeK,Zba,Zba,
      inclusionMatrix_mulVec_basisColumn,inclusionMatrix_mulVec_basisColumn]
  rw [Zap] at hr
  rw [matrix_mulVec_basisColumn] at he hr
  exact congrFun (he.trans hr.symm) x
end
section
open Matrix
open scoped Matrix ComplexConjugate
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
lemma Jw (lam:YoungDiagram) (i:Adjacent lam.cells.card):
    fx lam lam.cells.card rfl (adjacentPerm i)=dj i:=by
  change youngEndToMatrix lam (gP lam lam.cells.card rfl (adjacentPerm i))=_
  rw [oe]
  exact youngEndToMatrix_sigma i
lemma Nd (lam:YoungDiagram) (m:ℕ) (hm:lam.cells.card ≤ m)
    (ws:List (Adjacent lam.cells.card)):
    (od lam.cells.card m ws:Op (Bits (lam.cells.card*2*qubits m)))*
      aa (dz lam m hm)=
      aa (dz lam m hm)*
        fx lam lam.cells.card rfl ((ws.map adjacentPerm).prod):=by
  induction ws with
  | nil=>
    change (1:Op (Bits (lam.cells.card*2*qubits m)))*aa (dz lam m hm)=_
    simp only [List.map_nil,ZbN,map_one,ZaF,ZaO]
  | cons i ws ih=>
    have hU:(od lam.cells.card m (i::ws):Op (Bits (lam.cells.card*2*qubits m)))=
        (oA lam.cells.card m i:Op (Bits (lam.cells.card*2*qubits m)))*
          (od lam.cells.card m ws:Op (Bits (lam.cells.card*2*qubits m))):=rfl
    have aaO:(oA lam.cells.card m i:Op (Bits (lam.cells.card*2*qubits m)))*
        aa (dz lam m hm)=
        aa (dz lam m hm)*dj i:=
      youngCapacityUnitary_intertwines m hm i
    rw [hU,ZcE,Zcc,map_mul,Jw,Zad,ih,
      ← Zad,aaO,Zad]
end
section
open Matrix
open scoped Matrix ComplexConjugate
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
lemma Gg {n:ℕ} (lam:Shape n) (m:ℕ) (hm:n ≤ m)
    (ws:List (Adjacent n)):
    (od n m ws:Op (Bits (n*2*qubits m)))*
      aa (nC lam m hm)=
      aa (nC lam m hm)*
        fx lam.val n lam.property.1 ((ws.map adjacentPerm).prod):=by
  obtain ⟨lam,hn,hd⟩:=lam
  dsimp only [nC]
  subst n
  exact Nd lam m hm ws
end
section
open Matrix
open scoped Matrix ComplexConjugate
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
lemma PY {n q:ℕ} (lam:Shape n) (c:cV lam) (T:SYT lam.val):
    vB q lam c T=
      pE n q (al (diagramHookGrid (n+1) lam.val))
        (al (diagramHookGrid (n+1) (a8 lam c).val)) true
        (bb q (dc (a8 lam c).property.1
          (ba (eu lam c).property T).val)):=by
  let ctrl:=al (diagramHookGrid (n+1) lam.val)
  let label:=al (diagramHookGrid (n+1) (a8 lam c).val)
  let old:=bb q (dc lam.property.1 T.val)
  let last:=eh q (dG (eu lam c).property)
  have hc:(fun j=> Zao old last (ZaI (by ring:(n+1)*(q+q)=kK n q+(q+q)) j))=
      bb q (dc (a8 lam c).property.1
        (ba (eu lam c).property T).val):=by
    funext j
    have hh:=Qb (q:=q) lam c T
      (ZaI (by ring:(n+1)*(q+q)=kK n q+(q+q)) j)
    simpa only [Fin.cast_cast,ZeO,id_eq] using hh.symm
  change upPhysicalWord n q ctrl label true old last=_
  calc
    _=pE n q ctrl label true
        (fun j=> Zao old last (ZaI (by ring:(n+1)*(q+q)=kK n q+(q+q)) j)):=
      upPhysicalWord_eq_frame n q ctrl label true old last
    _=_:=congrArg (pE n q ctrl label true) hc
lemma JP {n q:ℕ} (lam:Shape n) (T:SYT lam.val) (hq:n+1 < 2^q):
    (i2 n q:Op (Bits (cw n q)))*ᵥbasisColumn (sE q lam T)=
      ∑ c:cV lam,
        (Zac ((spechtDim (a8 lam c):ℝ)/((n+1:ℕ)*(spechtDim lam:ℝ))):ℂ) •
          ak (pE n q (al (diagramHookGrid (n+1) lam.val))
            (al (diagramHookGrid (n+1) (a8 lam c).val)) true
            (bb q (dc (a8 lam c).property.1
              (ba (eu lam c).property T).val))):=by
  rw [Ri lam T hq]
  apply Zaj rfl
  intro c _
  rw [PY]
end
section
open Matrix
open scoped Matrix ComplexConjugate
lemma liftWireMatrix_widthCast {u w v:ℕ} (h:u=w) (e:Fin w ↪ Fin v) (A:Op (Bits u)):
    aP ((finCongr h).toEmbedding.trans e) A=
      aP e (Zai (o8 h) (o8 h) A):=by
  subst w
  rfl
lemma widthCast_intertwines {u w:ℕ} {a:Type} [Fintype a] [DecidableEq a]
    (h:u=w) (U:Zab (Bits u) ℂ) (e:a ↪ Bits u) (R:Op a)
    (hU:(U:Op (Bits u))*aa e=aa e*R):
    (py (o8 h) U:Op (Bits w))*
      aa (e.trans (o8 h).toEmbedding)=
      aa (e.trans (o8 h).toEmbedding)*R:=by
  subst w
  exact hU
end
section
open Matrix
open scoped Matrix ComplexConjugate
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
lemma Fc {n:ℕ} {a:Type} [Fintype a] [DecidableEq a]
    (U:Zab (Bits n) ℂ) (e:a ↪ Bits n) (R:Op a)
    (h:(U:Op (Bits n))*aa e=aa e*R):
    (aO U:Op (Bits (1+n)))*
      aa (e.trans (ag (b:=n) (fun _:Fin 1=> true)))=
      aa (e.trans (ag (b:=n) (fun _:Fin 1=> true)))*R:=by
  have hf:(aO U:Op (Bits (1+n)))*
      aa (ag (b:=n) (fun _:Fin 1=> true))=
      aa (ag (b:=n) (fun _:Fin 1=> true))*(U:Op (Bits n)):=
    flagControlledUnitary_fiber U true
  rw [← inclusion_mul_inclusion]
  rw [← Zad,hf,Zad,h,← Zad]
end
section
set_option maxHeartbeats 400000
open Matrix
open scoped Matrix ComplexConjugate
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
lemma KM {n:ℕ} (m:ℕ) (hm:n+1 ≤ m)
    (ws:List (Adjacent (n+1))) (ctrl label:Bits (nA n)) (flag:Bool) (mu:Shape (n+1)):
    (i1 n m ws:Op (Bits (cw n (qubits m))))*
      aa (pa m hm ctrl label flag mu)=
      aa (pa m hm ctrl label flag mu)*
        fx mu.val (n+1) mu.property.1 ((ws.map adjacentPerm).prod):=by
  let e:=upTableauWireSelection n (qubits m)
  let yJ:(n+1)*2*qubits m=(n+1)*(qubits m+qubits m):=by ring
  let code:=(nC mu m hm).trans (o8 yJ).toEmbedding
  let frame:=pE n (qubits m) ctrl label flag
  let U:=od (n+1) m ws
  let W:=py (o8 yJ) U
  let R:=fx mu.val (n+1) mu.property.1 ((ws.map adjacentPerm).prod)
  have hW:(W:Op (Bits ((n+1)*(qubits m+qubits m))))*aa code=aa code*R:=
    widthCast_intertwines yJ U (nC mu m hm) R (Gg mu m hm ws)
  have hU:(i1 n m ws:Op (Bits (cw n (qubits m))))=
      aP e (W:Op (Bits ((n+1)*(qubits m+qubits m)))):=
    liftWireMatrix_widthCast yJ e U
  change (i1 n m ws:Op (Bits (cw n (qubits m))))*
    aa (code.trans frame)=aa (code.trans frame)*R
  rw [hU,← inclusion_mul_inclusion,← Zad]
  have hf:aP e (W:Op (Bits ((n+1)*(qubits m+qubits m))))*aa frame=
      aa frame*(W:Op (Bits ((n+1)*(qubits m+qubits m)))):=liftWireMatrix_attach_intertwines _ _ _
  rw [hf,Zad,hW,← Zad]
end
section
namespace BooleanPrograms
attribute [-simp] bool_false bool_true
end BooleanPrograms
end
section
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
end
section
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma W_ {a b:Type} [DecidableEq a] [DecidableEq b]
    (e:a ↪ b) (i j x:a):Zbv (e i) (e j) (e x)=e (Zbv i j x):=by
  by_cases hi:x=i
  · subst x
    rw [ZdG,ZdG]
  · by_cases hj:x=j
    · subst x
      rw [Zec,Zec]
    · rw [ZcY (fun h=> hi (e.injective h)) (fun h=> hj (e.injective h)),
        ZcY hi hj]
lemma F5 (n q:ℕ) (g:Zae (Fin (n+1))) (a:Fin n):
    oN n q (fS n q g) a=au q (g a.castSucc).val:=by
  funext j
  simp only [oN,fS,ZaS,Zah]
lemma zF (n q:ℕ) (g:Zae (Fin (n+1))):
    mS n q (fS n q g)=au q (g (Zal n)).val:=by
  funext j
  simp only [mS,fS,ZaT]
lemma Pu (n q:ℕ) (hq:n+1 ≤ 2^q) (g:Zae (Fin (n+1))):
    nK n q (fS n q g)=
      gn n q ((bY n).symm g):=by
  let p:=(bY n).symm g
  have hi:p.1=g (Zal n):=M7 n g
  have hrow (a:Fin n):Zbv (g (Zal n)) (Zal n) (g a.castSucc)=(p.2 a).castSucc:=by
    have he:=congrArg (fun h:Zae (Fin (n+1))=> h a.castSucc) (V_ n g)
    rw [prefixPermutation_castSucc] at he
    simpa only [cK,Equiv.swap_inv,Zfw] using he.symm
  funext j
  change oM n q (fS n q g) j=gn n q p j
  refine Zao (fun i=> ?_) (fun j=> ?_) j
  · obtain ⟨⟨a,j⟩,rfl⟩:=(finProdFinEquiv:Fin n×Fin q ≃ _).surjective i
    change oN n q (oM n q (fS n q g)) a j=_
    rw [cosetWordMap_row,F5,zF,swapWords_eq_swap]
    have he:=W_ (vt (n+1) q hq)
      (g (Zal n)) (Zal n) (g a.castSucc)
    have hh:Zbv (au q (g (Zal n)).val) (au q n)
        (au q (g a.castSucc).val)=au q (p.2 a).val:=by
      change Zbv (au q (g (Zal n)).val) (au q n)
        (au q (g a.castSucc).val)=
          au q (Zbv (g (Zal n)) (Zal n) (g a.castSucc)).val at he
      rw [hrow] at he
      exact he
    rw [hh]
    simp only [gn,ZaS,Zah]
  · change mS n q (oM n q (fS n q g)) j=_
    rw [cosetWordMap_last,zF]
    simp only [gn,ZaT,hi]
end
section
open Matrix
open scoped Matrix ComplexConjugate
lemma YA {t a:Type} [Fintype t] [Fintype a] [DecidableEq t] [DecidableEq a] (i j:t):
    (aa (eY (a:=a) i))ᴴ*aa (eY (a:=a) j)=
      if i=j then (1:Op a) else 0:=by
  by_cases hij:i=j
  · subst j
    rw [if_pos rfl]
    exact a6 _
  · rw [if_neg hij]
    ext x y
    simp only [Zav,ZaH,aa,apply_ite,star_one,star_zero,ZeE]
    apply ZcW
    intro z _
    by_cases hz:z=eY i x
    · have hz':z≠eY j y:=by
        intro he
        exact hij (congrArg ZaU (hz.symm.trans he))
      simp only [if_pos hz,if_neg hz',mul_zero]
    · simp only [if_neg hz,zero_mul,ite_self]
lemma isometry_product_columns_gram {t a b:Type} [Fintype t] [Fintype a] [Fintype b]
    [DecidableEq t] [DecidableEq a] [DecidableEq b]
    (H:Matrix b (t×a) ℂ) (hH:Hᴴ*H=1) (i j:t):
    (H*aa (eY (a:=a) i))ᴴ*(H*aa (eY (a:=a) j))=
      if i=j then (1:Op a) else 0:=by
  rw [ZaN,Zad,← Zad Hᴴ,hH,ZaF]
  exact YA i j
end
section
namespace BooleanPrograms
attribute [-simp] bool_false bool_true
end BooleanPrograms
end
section
namespace BooleanPrograms
end BooleanPrograms
end
section
open BooleanPrograms
end
section
open BooleanPrograms
end
section
end
section
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
end
section
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases BooleanPrograms
end
section
open BooleanPrograms QAlgorithms.Papers.Independent.Renew46.P26
end
section
end
section
set_option maxHeartbeats 800000
open BooleanPrograms
end
section
set_option maxHeartbeats 600000
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases BooleanPrograms
end
section
set_option maxHeartbeats 600000
open BooleanPrograms
end
section
open Matrix
open scoped Matrix ComplexConjugate
open BooleanPrograms
end
section
open Matrix
open scoped Matrix ComplexConjugate
lemma blockDiagonal'_fiber {L:Type} {A B:L → Type} [Fintype L] [DecidableEq L]
    [∀ l,Fintype (A l)] [∀ l,Fintype (B l)] [∀ l,DecidableEq (A l)] [∀ l,DecidableEq (B l)]
    (F:(l:L) → Matrix (A l) (B l) ℂ) (l:L):
    Zbq F*aa (df B l)=
      aa (df A l)*F l:=by
  ext ⟨k,y⟩ x
  rw [wG]
  by_cases h:k=l
  · subst k
    simp [Zej,aa,df,Zav]
  · have hn (z:A l):(⟨k,y⟩:Σ j,A j)≠⟨l,z⟩:=fun he=> h (congrArg ZcI he)
    simp only [ZaY,id_eq,Zej,dif_neg h]
    simp only [Zav,aa,df,Zas,if_neg (hn _),zero_mul,Zbh]
    exact dif_neg h
lemma Ir {L:Type} {A B:L → Type} [Fintype L] [DecidableEq L]
    [∀ l,Fintype (A l)] [∀ l,Fintype (B l)] [∀ l,DecidableEq (A l)] [∀ l,DecidableEq (B l)]
    (F:(l:L) → Matrix (A l) (B l) ℂ) (hF:∀ l,(F l)ᴴ*F l=1):
    (Zbq F)ᴴ*Zbq F=1:=by
  rw [Zgn,← ZeP]
  have he:(fun l=> (F l)ᴴ*F l)=(fun l=> (1:Op (B l))):=funext hF
  rw [he]
  exact Matrix.blockDiagonal'_one
end
section
open Matrix
open scoped Matrix ComplexConjugate
lemma O9 {a b c:Type} [Fintype a] [Fintype b] [Fintype c]
    [DecidableEq a] [DecidableEq b] [DecidableEq c]
    (E:Matrix c b ℂ) (F:Matrix b a ℂ) (hE:Eᴴ*E=1) (hF:Fᴴ*F=1):(E*F)ᴴ*(E*F)=1:=by
  rw [ZaN,Zad,← Zad Eᴴ,hE,ZaF,hF]
lemma IZ {n:ℕ} (m:ℕ) (hm:n+1 ≤ m):
    (g5 m hm)ᴴ*g5 m hm=1:=by
  apply O9
  · apply O9
    · exact a6 _
    · exact Ir _ (fun lam=> youngInductionMatrix_right_unitary lam)
  · exact a6 _
lemma AU {n:ℕ} (m:ℕ) (hm:n+1 ≤ m) (lam:Shape n):
    g5 m hm*aa (nF lam)=os m hm lam:=by
  have hs:aa (inductionInputShuffle n).toEmbedding*aa (nF lam)=
      aa (df (fun mu:Shape n=> Fin (n+1)×Fin (spechtDim mu)) lam):=by
    rw [inclusion_mul_inclusion]
    rfl
  have ho:aa (tb m hm)*
      aa (df (fun mu:Shape n=> ed mu) lam)=
      aa (kt m hm lam):=by
    rw [inclusion_mul_inclusion]
    rfl
  unfold g5 os
  rw [Zad,hs,Zad,
    blockDiagonal'_fiber,← Zad,ho]
lemma ya {n:ℕ} (m:ℕ) (hq:n ≤ 2^qubits m) (i:Fin (n+1)):
    aa (b9 m hq i)=
      aa (jv m hq)*
        aa (eY (a:=cz n) i):=by
  rw [inclusion_mul_inclusion]
  rfl
end
section
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
end
section
end
section
set_option maxHeartbeats 600000
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
end
section
open Matrix
open scoped Matrix ComplexConjugate
variable {a b:Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
lemma NR (E F:Matrix b a ℂ)
    (hE:Eᴴ*E=1) (hF:Fᴴ*F=1) (hEF:Eᴴ*F=0):
    (fe E F hE hF hEF:Op b)*E=F:=by
  have h:=unitaryExtension_intertwines (eE E F)
    (isometryPairMatrix_isometry E F hE hF hEF) (ah (pG a))
  ext x j
  have he:=congrArg (fun A:Matrix b (a×Bool) ℂ=> A x (j,false)) h
  change (∑ y,(fe E F hE hF hEF:Op b) x y*E y j)=_
  simpa only [fe,ke,Zav,eE,if_false,Zbf,
    eo,Zbx,ZdX,pG,ZaQ,
    Bool.not_false,ZbM,and_true,and_false,ite_false,mul_ite,mul_one,mul_zero,
    zero_add,Zcg,Zat,if_true] using he
lemma zv (E F:Matrix b a ℂ)
    (hE:Eᴴ*E=1) (hF:Fᴴ*F=1) (hEF:Eᴴ*F=0)
    {c:Type} [Fintype c] (G:Matrix b c ℂ) (hEG:Eᴴ*G=0) (hFG:Fᴴ*G=0):
    (fe E F hE hF hEF:Op b)*G=G:=by
  have hJG:(eE E F)ᴴ*G=0:=by
    ext ⟨i,s⟩ j
    have he:=congrArg (fun A:Matrix a c ℂ=> A i j) hEG
    have hf:=congrArg (fun A:Matrix a c ℂ=> A i j) hFG
    cases s <;> simpa only [Zav,ZaH,eE,
      Zbf,if_false,if_true,ZeE] using (by first | exact he | exact hf)
  change bh (eE E F) _*G=G
  unfold bh
  rw [Zfe,Zff,ZaF,Zad,hJG,Matrix.mul_zero,
    Zad,hJG,Matrix.mul_zero,zero_add,sub_zero]
end
section
set_option maxHeartbeats 400000
open Matrix
open scoped Matrix ComplexConjugate
end
section
set_option maxHeartbeats 600000
open Matrix
open scoped Matrix ComplexConjugate
end
section
open Matrix
open scoped Matrix ComplexConjugate
lemma C5 {n:ℕ} (U:Zab (Bits n) ℂ) (x:Bits n):
    (aO U:Op (Bits (1+n)))*ᵥbasisColumn (ag (fun _:Fin 1=> false) x)=
      ak (ag (fun _:Fin 1=> false) x):=by
  have h:((if (fun _:Fin 1=> false) 0 then U else 1):Op (Bits n))*ᵥbasisColumn x=
      ∑ _:Unit,(1:ℂ) • ak x:=by
    simp only [Zbf,if_false,Zfy,one_smul]
    exact ZbW _
  have he:=wV (fun z:Bits 1=> if z 0 then U else 1)
    (fun _:Fin 1=> false) x (fun _:Unit=> (1:ℂ)) (fun _=> x) h
  change (a3 (fun z:Bits 1=> if z 0 then U else 1):Op (Bits (1+n)))*ᵥ
    ak (ag (fun _:Fin 1=> false) x)=_
  simpa only [Zfy,one_smul] using he
lemma suffixLift_basis_column {a b:ℕ} (U:Zab (Bits b) ℂ) (z:Bits a) (x y:Bits b)
    (h:(U:Op (Bits b))*ᵥbasisColumn x=ak y):
    (c6 (ig a b) U:Op (Bits (a+b)))*ᵥbasisColumn (ag z x)=
      ak (ag z y):=by
  have he:=suffixLift_preparation_column (t:=Unit) U z x (fun _=> (1:ℂ)) (fun _=> y) (by simpa using h)
  simpa only [Zfy,one_smul] using he
lemma BO {a:Type} [Fintype a] [DecidableEq a] (v:a → ℂ):
    v=∑ i:a,v i • ak i:=by
  funext j
  simp only [Zcn,Zco,smul_eq_mul,ak,mul_ite,mul_one,mul_zero]
  simp
lemma S9 {a b:Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (A:Op b) (e:a ↪ b) (R:Op a)
    (h:A*aa e=aa e*R) (x:a):
    A*ᵥbasisColumn (e x)=∑ y:a,R y x • ak (e y):=by
  rw [← inclusionMatrix_mulVec_basisColumn e x,Zap,h,← Zap]
  have he:R*ᵥbasisColumn x=∑ y:a,R y x • ak y:=by
    rw [matrix_mulVec_basisColumn]
    exact BO _
  rw [he,Zbs]
  simp only [Zba,inclusionMatrix_mulVec_basisColumn]
end
section
open Matrix
open scoped Matrix ComplexConjugate
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
lemma OI (n q:ℕ) (old:Bits (n*(q+q))) (x:Bits (a2 (n+1) q)):
    (i2 n q:Op (Bits (cw n q)))*ᵥ
      ak (ag old (ag (fun _:Fin 1=> false) x))=
      ak (ag old (ag (fun _:Fin 1=> false) x)):=
  suffixLift_basis_column _ _ _ _ (C5 _ x)
lemma inductionConjugator_inactive (n m:ℕ) (ws:List (Adjacent (n+1)))
    (old:Bits (n*(qubits m+qubits m))) (x:Bits (a2 (n+1) (qubits m))):
    (oa n m ws:Op (Bits (aq n m)))*ᵥ
      ak (ag (fun _:Fin 1=> false)
        (ag old (ag (fun _:Fin 1=> false) x)))=
      ak (ag (fun _:Fin 1=> false)
        (ag old (ag (fun _:Fin 1=> false) x))):=by
  change ((aO (i1 n m ws):Op (Bits (aq n m)))*
    (c6 (ig 1 (cw n (qubits m))) (i2 n (qubits m)):
      Op (Bits (aq n m))))*ᵥbasisColumn _=_
  rw [← Zap]
  have h:=suffixLift_basis_column (i2 n (qubits m)) (fun _:Fin 1=> false)
    (ag old (ag (fun _:Fin 1=> false) x))
    (ag old (ag (fun _:Fin 1=> false) x))
    (OI n (qubits m) old x)
  rw [h,C5]
lemma I0 {n:ℕ} (m:ℕ) (hq:n ≤ 2^qubits m)
    (lam:Shape n) (ws:List (Adjacent (n+1))) (i:Fin (n+1)) (P:Fin (spechtDim lam)):
    (oa n m ws:Op (Bits (aq n m)))*ᵥ
      ak (fM m hq lam (i,P))=ak (fM m hq lam (i,P)):=
  inductionConjugator_inactive n m ws _ _
end
section
open Matrix
open scoped Matrix ComplexConjugate
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
lemma Gj {n:ℕ} (lam:Shape n) (c:cV lam)
    (i:Fin (n+1)) (P:Fin (spechtDim lam)) (U:SYT (a8 lam c).val):
    b1 lam (kC lam ⟨c,U⟩) (i,P)=
      (Zac ((spechtDim (a8 lam c):ℝ)/((n+1:ℕ)*(spechtDim lam:ℝ))):ℂ)*
        fx (a8 lam c).val (n+1) (a8 lam c).property.1
          (cK i) U (ba (eu lam c).property ((aK lam).symm P)):=by
  have he:kC lam ⟨c,U⟩=⟨eu lam c,aK (a8 lam c) U⟩:=rfl
  rw [he]
  have h:=Ha lam (eu lam c) i ((aK lam).symm P) U
  rw [u_]
  simp only [Zbu,Zdn,eu] at h
  convert h using 1 <;> rfl
lemma yj {a b c:Type} [Fintype a] [Fintype b] [Fintype c]
    [DecidableEq a] [DecidableEq b] [DecidableEq c] (e:a ↪ c) (A:Matrix a b ℂ) (x:b):
    (aa e*A)*ᵥbasisColumn x=∑ y:a,A y x • ak (e y):=by
  rw [← Zap,matrix_mulVec_basisColumn]
  conv_lhs=> rw [BO (fun y=> A y x)]
  rw [Zbs]
  simp only [Zba,inclusionMatrix_mulVec_basisColumn]
lemma HQ {n:ℕ} (m:ℕ) (hm:n+1 ≤ m) (lam:Shape n)
    (i:Fin (n+1)) (P:Fin (spechtDim lam)):
    gR m hm lam i*ᵥbasisColumn P=
      ∑ c:cV lam,∑ U:SYT (a8 lam c).val,
        b1 lam (kC lam ⟨c,U⟩) (i,P) •
          ak (ag (fun _:Fin 1=> true)
            (pa m hm (al (diagramHookGrid (n+1) lam.val))
              (al (diagramHookGrid (n+1) (a8 lam c).val)) true
              (a8 lam c) U)):=by
  unfold gR os
  rw [← Zap,inclusionMatrix_mulVec_basisColumn,yj]
  dsimp only [eY,Zas]
  have hsum:=(kC lam).sum_comp (fun z:ed lam=>
    b1 lam z (i,P) • ak (kt m hm lam z))
  rw [← hsum,Zcz]
  apply Zaj rfl
  intro c _
  apply Zaj rfl
  intro U _
  congr 1
  congr 1
  have he:kC lam ⟨c,U⟩=⟨eu lam c,aK (a8 lam c) U⟩:=rfl
  rw [he]
  dsimp only [kt,Zas,eu]
  rw [Zah]
end
section
set_option maxHeartbeats 800000
open Matrix
open scoped Matrix ComplexConjugate
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
lemma Kg {n:ℕ} (m:ℕ) (hm:n+1 ≤ m) (hq:n+1 < 2^qubits m)
    (lam:Shape n) (ws:List (Adjacent (n+1))) (i:Fin (n+1))
    (hws:(ws.map adjacentPerm).prod=cK i) (P:Fin (spechtDim lam)):
    (oa n m ws:Op (Bits (aq n m)))*ᵥ
      ak (il m (by omega) lam P)=
      gR m hm lam i*ᵥbasisColumn P:=by
  let T:SYT lam.val:=(aK lam).symm P
  let ctrl:=al (diagramHookGrid (n+1) lam.val)
  let coeff (c:cV lam):ℂ:=
    (Zac ((spechtDim (a8 lam c):ℝ)/((n+1:ℕ)*(spechtDim lam:ℝ))):ℂ)
  let branch (c:cV lam):=
    pE n (qubits m) ctrl
      (al (diagramHookGrid (n+1) (a8 lam c).val)) true
      (bb (qubits m) (dc (a8 lam c).property.1
        (ba (eu lam c).property T).val))
  have hUp:(c6 (ig 1 (cw n (qubits m))) (i2 n (qubits m)):
      Op (Bits (aq n m)))*ᵥ
      ak (ag (fun _:Fin 1=> true) (sE (qubits m) lam T))=
      ∑ c:cV lam,coeff c • ak (ag (fun _:Fin 1=> true) (branch c)):=
    suffixLift_preparation_column _ _ _ _ _ (JP lam T hq)
  change ((aO (i1 n m ws):Op (Bits (aq n m)))*
    (c6 (ig 1 (cw n (qubits m))) (i2 n (qubits m)):
      Op (Bits (aq n m))))*ᵥ
        ak (ag (fun _:Fin 1=> true) (sE (qubits m) lam T))=_
  rw [← Zap,hUp,Zbs,HQ]
  simp only [Zba]
  apply Zaj rfl
  intro c _
  let mu:=a8 lam c
  let label:=al (diagramHookGrid (n+1) mu.val)
  let e:=pa m hm ctrl label true mu
  let V:=i1 n m ws
  let R:=fx mu.val (n+1) mu.property.1 (cK i)
  let appendT:=ba (eu lam c).property T
  have hR:(V:Op (Bits (cw n (qubits m))))*aa e=aa e*R:=by
    have h:=KM m hm ws ctrl label true mu
    rw [hws] at h
    exact h
  have hflag:=Fc V e R hR
  have hcol:=S9 (aO V:Op (Bits (aq n m)))
    (e.trans (ag (fun _:Fin 1=> true))) R hflag appendT
  have he:e appendT=branch c:=upEncodedTableauFrame_apply m hm ctrl label true mu appendT
  calc
    _=coeff c • ((aO V:Op (Bits (aq n m)))*ᵥ
        ak ((e.trans (ag (fun _:Fin 1=> true))) appendT)):=
      congrArg (fun v:Bits (cw n (qubits m))=> coeff c •
        ((aO V:Op (Bits (aq n m)))*ᵥ
          ak (ag (fun _:Fin 1=> true) v))) he.symm
    _=coeff c • (∑ U:SYT mu.val,R U appendT •
        ak ((e.trans (ag (fun _:Fin 1=> true))) U)):=congrArg (fun v=> coeff c • v) hcol
    _=_:=by
      rw [ZcJ]
      apply Zaj rfl
      intro U _
      rw [smul_smul,Gj]
      rfl
lemma inductionConjugator_seed {n:ℕ} (m:ℕ) (hm:n+1 ≤ m) (hq:n+1 < 2^qubits m)
    (lam:Shape n) (ws:List (Adjacent (n+1))) (i:Fin (n+1))
    (hws:(ws.map adjacentPerm).prod=cK i):
    (oa n m ws:Op (Bits (aq n m)))*aa (il m (by omega) lam)=
      gR m hm lam i:=by
  ext x P
  have h:=Kg m hm hq lam ws i hws P
  rw [← inclusionMatrix_mulVec_basisColumn (il m (by omega) lam) P,Zap,
    matrix_mulVec_basisColumn,matrix_mulVec_basisColumn] at h
  exact congrFun h x
end
section
open Matrix
open scoped Matrix ComplexConjugate
lemma isometryPairMatrix_left_mul {a b:Type} [Fintype b]
    (P:Op b) (E F:Matrix b a ℂ):
    P*eE E F=eE (P*E) (P*F):=by
  ext x ⟨i,s⟩
  cases s <;> simp only [Zav,eE,Zbf,if_false,if_true]
lemma Cs {a b:Type} [Fintype a] [Fintype b] [DecidableEq b]
    (P:Zab b ℂ) (E F:Matrix b a ℂ):
    ((P:Op b)*E)ᴴ*((P:Op b)*F)=Eᴴ*F:=by
  have hP:(P:Op b)ᴴ*(P:Op b)=1:=P.property.1
  rw [ZaN]
  calc
    _=Eᴴ*((P:Op b)ᴴ*(P:Op b))*F:=by simp only [Zad]
    _=_:=by rw [hP,ZaO]
lemma GK {a b:Type} [Fintype a] [Fintype b]
    [DecidableEq a] [DecidableEq b] (P:Zab b ℂ) (E F:Matrix b a ℂ)
    (hE:Eᴴ*E=1) (hF:Fᴴ*F=1) (hEF:Eᴴ*F=0):
    (P:Op b)*(fe E F hE hF hEF:Op b)*(P:Op b)ᴴ=
      (fe ((P:Op b)*E) ((P:Op b)*F)
        (by rw [Cs,hE]) (by rw [Cs,hF])
        (by rw [Cs,hEF]):Op b):=by
  have hPE:(P:Op b)*eE E F=eE ((P:Op b)*E) ((P:Op b)*F):=
    isometryPairMatrix_left_mul _ _ _
  have he:=Bg P (eE E F)
    (eE ((P:Op b)*E) ((P:Op b)*F)) (ah (pG a):Op (a×Bool)) hPE
  have hPP:(P:Op b)*(P:Op b)ᴴ=1:=P.property.2
  change (P:Op b)*bh (eE E F) _*(P:Op b)ᴴ=_
  rw [he,Zad,hPP,ZaO]
  rfl
end
section
open Matrix
open scoped Matrix ComplexConjugate
variable {a b t:Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b] [DecidableEq t]
lemma DF (E F:t → Matrix b a ℂ)
    (hE:∀ j k,(E j)ᴴ*E k=if j=k then 1 else 0)
    (hF:∀ j k,(F j)ᴴ*F k=if j=k then 1 else 0)
    (hEF:∀ j k,(E j)ᴴ*F k=0) (j k:t):
    (lZ E F hE hF hEF j:Op b)*E k=if j=k then F k else E k:=by
  by_cases hjk:j=k
  · subst k
    simp only [ite_true]
    exact NR _ _ _ _ _
  · rw [if_neg hjk]
    apply zv
    · simpa only [hjk,if_false] using hE j k
    · have h:=congrArg Matrix.conjTranspose (hEF k j)
      simpa only [ZaN,Zce,Matrix.conjTranspose_zero] using h
lemma HJ (E F:t → Matrix b a ℂ)
    (hE:∀ j k,(E j)ᴴ*E k=if j=k then 1 else 0)
    (hF:∀ j k,(F j)ᴴ*F k=if j=k then 1 else 0)
    (hEF:∀ j k,(E j)ᴴ*F k=0) (j k:t) (hjk:j≠k):
    (lZ E F hE hF hEF j:Op b)*F k=F k:=by
  apply zv
  · exact hEF j k
  · simpa only [hjk,if_false] using hF j k
lemma NQ (E F:t → Matrix b a ℂ)
    (hE:∀ j k,(E j)ᴴ*E k=if j=k then 1 else 0)
    (hF:∀ j k,(F j)ᴴ*F k=if j=k then 1 else 0)
    (hEF:∀ j k,(E j)ᴴ*F k=0) (ks:List t) (hks:ks.Nodup) (j:t):
    ((ks.map (lZ E F hE hF hEF)).prod:Op b)*E j=
      if j∈ks then F j else E j:=by
  induction ks with
  | nil=> simp only [List.map_nil,ZbN,Zdl,ZaF,Zcj,ite_false]
  | cons k ks ih=>
    have hn:=List.nodup_cons.mp hks
    rw [ZcE,Zcc]
    change ((lZ E F hE hF hEF k:Op b)*
      ((ks.map (lZ E F hE hF hEF)).prod:Op b))*E j=_
    rw [Zad,ih hn.2]
    by_cases hjk:k=j
    · subst j
      rw [if_neg hn.1,DF]
      simp only [ite_true,List.mem_cons_self]
    · by_cases hj:j∈ks
      · rw [if_pos hj,HJ E F hE hF hEF k j hjk]
        simp only [Zca,hj,or_true,ite_true]
      · rw [if_neg hj,DF,if_neg hjk]
        simp only [Zca,Zbg hjk,hj,false_or,ite_false]
end
section
open Matrix
open scoped Matrix ComplexConjugate
lemma YR {a b:Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (P:Zab b ℂ) (E B F:Matrix b a ℂ)
    (hE:Eᴴ*E=1) (hB:Bᴴ*B=1) (hEB:Eᴴ*B=0)
    (hF:Fᴴ*F=1) (hEF:Eᴴ*F=0)
    (hPE:(P:Op b)*E=E) (hPB:(P:Op b)*B=F):
    (P:Op b)*(fe E B hE hB hEB:Op b)*(P:Op b)ᴴ=
      (fe E F hE hF hEF:Op b):=by
  have h:=GK P E B hE hB hEB
  simpa only [hPE,hPB] using h
lemma UA {a b t:Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    [DecidableEq t] (E F:t → Matrix b a ℂ) (B:Matrix b a ℂ)
    (hE:∀ j k,(E j)ᴴ*E k=if j=k then 1 else 0)
    (hF:∀ j k,(F j)ᴴ*F k=if j=k then 1 else 0)
    (hEF:∀ j k,(E j)ᴴ*F k=0)
    (hB:Bᴴ*B=1) (hEB:∀ j,(E j)ᴴ*B=0)
    (P:t → Zab b ℂ)
    (hPE:∀ j,(P j:Op b)*E j=E j) (hPB:∀ j,(P j:Op b)*B=F j)
    (ks:List t) (hks:ks.Nodup) (j:t):
    ((ks.map (fun k=> P k*fe (E k) B (by simpa using hE k k) hB (hEB k)*star (P k))).prod:Op b)*E j=
      if j∈ks then F j else E j:=by
  have hstep (k:t):P k*fe (E k) B (by simpa using hE k k) hB (hEB k)*star (P k)=
      lZ E F hE hF hEF k:=by
    apply ZaC
    exact YR (P k) (E k) B (F k) (by simpa using hE k k) hB (hEB k)
      (by simpa using hF k k) (hEF k k) (hPE k) (hPB k)
  simp only [hstep]
  exact NQ E F hE hF hEF ks hks j
end
section
set_option maxHeartbeats 600000
open Matrix
open scoped Matrix ComplexConjugate
open QAlgorithms.Papers.Independent.Renew46.P26
lemma Mu (n:ℕ) (i:Fin (n+1)):
    ((lM n i).map adjacentPerm).prod=cK i:=
  (vf n i).choose_spec.2
lemma Qm {n:ℕ} (m:ℕ) (hm:n+1 ≤ m) (hq:n+1 < 2^qubits m)
    (lam:Shape n) (i:Fin (n+1)):
    (ek n m i:Op (Bits (aq n m)))*aa (il m (by omega) lam)=
      gR m hm lam i:=
  inductionConjugator_seed m hm hq lam (lM n i) i (Mu n i)
end
section
set_option maxHeartbeats 600000
open Matrix
open scoped Matrix ComplexConjugate
lemma RM {n:ℕ} (m:ℕ) (hq:n ≤ 2^qubits m) (i j:Fin (n+1)):
    (aa (b9 m hq i))ᴴ*aa (b9 m hq j)=
      if i=j then (1:Op (cz n)) else 0:=by
  rw [ya,ya]
  exact isometry_product_columns_gram _ (a6 _) i j
lemma Ql {n:ℕ} (m:ℕ) (hm:n+1 ≤ m) (i j:Fin (n+1)):
    (ef m hm i)ᴴ*ef m hm j=
      if i=j then (1:Op (cz n)) else 0:=
  isometry_product_columns_gram _ (IZ m hm) i j
lemma GO {n:ℕ} (m:ℕ) (hm:n+1 ≤ m) (i:Fin (n+1)) (lam:Shape n):
    ef m hm i*aa (pe lam)=gR m hm lam i:=by
  have hc:aa (eY (a:=cz n) i)*aa (pe lam)=
      aa (nF lam)*aa (eY (a:=Fin (spechtDim lam)) i):=by
    rw [inclusion_mul_inclusion,inclusion_mul_inclusion]
    rfl
  unfold ef gR
  rw [Zad,hc,← Zad,AU]
lemma Dg {n:ℕ} (m:ℕ) (hm:n+1 ≤ m) (hq:n ≤ 2^qubits m) (i j:Fin (n+1)):
    (aa (b9 m hq i))ᴴ*ef m hm j=0:=by
  have hJ:(aa (b9 m hq i))ᴴ*aa (tb m hm)=0:=by
    apply inclusion_disjoint_gram
    intro x y he
    have hh:=(registerFiber_eq_parts _ _ _ _).mp he
    exact Bool.false_ne_true (congrFun hh.1 (0:Fin 1))
  unfold ef g5
  simp only [Zad]
  rw [← Zad,hJ,Matrix.zero_mul]
lemma HR {n:ℕ} (m:ℕ) (hq:n ≤ 2^qubits m) (i:Fin (n+1)):
    (ek n m i:Op (Bits (aq n m)))*aa (b9 m hq i)=
      aa (b9 m hq i):=by
  ext x s
  rcases s with ⟨lam,P⟩
  rw [wG]
  have hc:=I0 m hq lam (lM n i) i P
  rw [matrix_mulVec_basisColumn] at hc
  have hh:=congrFun hc x
  by_cases he:x=fM m hq lam (i,P)
  · simpa only [ZaY,id_eq,ak,aa,if_pos he,
      ek,b9,Zas] using hh
  · simpa only [ZaY,id_eq,ak,aa,if_neg he,
      ek,b9,Zas] using hh
lemma I1 {n:ℕ} (m:ℕ) (hm:n+1 ≤ m) (hq:n+1 < 2^qubits m) (i:Fin (n+1)):
    (ek n m i:Op (Bits (aq n m)))*aa (fU m (by omega))=
      ef m hm i:=by
  ext x s
  rcases s with ⟨lam,P⟩
  let U:Op (Bits (aq n m)):=ek n m i
  let seed:=fU (n:=n) m (by omega)
  have hleft:=congrArg (fun M:Matrix (Bits (aq n m)) (cz n) ℂ=> M x ⟨lam,P⟩)
    (wG U seed)
  have adb:U.submatrix id (il m (by omega) lam)=gR m hm lam i:=
    (wG U (il m (by omega) lam)).symm.trans (Qm m hm hq lam i)
  have hl:=congrArg (fun M:Matrix (Bits (aq n m)) (Fin (spechtDim lam)) ℂ=> M x P) adb
  have adp:(ef m hm i).submatrix id (pe lam)=gR m hm lam i:=
    (wG (ef m hm i) (pe lam)).symm.trans
      (GO m hm i lam)
  have hg:=congrArg (fun M:Matrix (Bits (aq n m)) (Fin (spechtDim lam)) ℂ=> M x P) adp
  exact hleft.trans (hl.trans hg.symm)
end
section
set_option maxHeartbeats 800000
open Matrix
open scoped Matrix ComplexConjugate
lemma CN (n m:ℕ) (hm:n+1 ≤ m) (hB:n+1 < 2^qubits m):
    (dF n m (by omega):Op (Bits (aq n m)))*
      aa (jv m (by omega))=g5 m hm:=by
  let hq:n ≤ 2^qubits m:=by omega
  let E:=fun i:Fin (n+1)=> aa (b9 m hq i)
  let F:=ef m hm
  let B:=aa (fU m hq)
  let P:=ek n m
  have hE:∀ i j,(E i)ᴴ*E j=if i=j then (1:Op (cz n)) else 0:=RM m hq
  have hF:∀ i j,(F i)ᴴ*F j=if i=j then (1:Op (cz n)) else 0:=Ql m hm
  have hEF:∀ i j,(E i)ᴴ*F j=0:=Dg m hm hq
  have adv:Bᴴ*B=1:=a6 _
  have hEB:∀ i,(E i)ᴴ*B=0:=qi m hq
  have hPE:∀ i,(P i:Op (Bits (aq n m)))*E i=E i:=HR m hq
  have hPB:∀ i,(P i:Op (Bits (aq n m)))*B=F i:=I1 m hm hB
  have ha (i:Fin (n+1)):(dF n m hq:Op (Bits (aq n m)))*E i=F i:=by
    have h:=UA E F B hE hF hEF adv hEB P hPE hPB
      (ZeA (n+1)) (List.nodup_finRange _) i
    simp only [List.mem_finRange,if_true] at h
    convert h using 1 <;> rfl
  ext x p
  rcases p with ⟨i,R⟩
  have h:=ha i
  change (dF n m hq:Op (Bits (aq n m)))*
      aa (b9 m hq i)=
      g5 m hm*aa (eY (a:=cz n) i) at h
  rw [ya,← Zad] at h
  simp only [wG,ZaY,id_eq,eY,Zas] at h
  have hleft:=congrArg
    (fun M:Matrix (Bits (aq n m)) (Fin (n+1)×cz n) ℂ=> M x (i,R))
    (wG (dF n m hq:Op (Bits (aq n m)))
      (jv m hq))
  exact hleft.trans (congrArg (fun M=> M x R) h)
end
section
open Matrix
open scoped Matrix ComplexConjugate
open QAlgorithms.Papers.Independent.Renew46.P26
end
section
open Matrix
open scoped Matrix ComplexConjugate ENNReal
variable {ι:Type} {F n m q L r:ι → ℕ}
end
section
variable {ι:Type} {F n B q m:ι → ℕ}
end
section
set_option maxHeartbeats 600000
open Matrix
open scoped Matrix ComplexConjugate
end
section
open Matrix
open scoped Matrix ComplexConjugate ENNReal
end
section
end
section
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma Px {N r:ℕ} (j:Fin N) (x:Bits (N*r)):0 < ∑ i:Fin N,e5 j x i:=by
  have hj:e5 j x j=1:=if_pos ⟨le_rfl,rfl⟩
  have h:=ZeW (fun i hi=> ZaE (e5 j x i)) (Zat j)
  rw [hj] at h
  omega
end
section
open Matrix
lemma Fy {a b:ℕ} {I:Type} [Fintype I]
    (U:Bits a → Zab (Bits b) ℂ) (z:Bits a) (w:Bits b)
    (c:I → ℂ) (v:I → Bits b)
    (h:(U z:Op (Bits b))*ᵥbasisColumn w=∑ i,c i • ak (v i)):
    (a3 U:Op (Bits (a+b)))*ᵥbasisColumn (ag z w)=
      ∑ i,c i • ak (ag z (v i)):=by
  have hi:=xD U z
  calc
    _=(a3 U:Op (Bits (a+b)))*ᵥ
        (aa (ag z)*ᵥbasisColumn w):=by
      rw [inclusionMatrix_mulVec_basisColumn]
    _=((a3 U:Op (Bits (a+b)))*aa (ag z))*ᵥbasisColumn w:=
      Zap _ _ _
    _=(aa (ag z)*(U z:Op (Bits b)))*ᵥbasisColumn w:=
      congrArg (fun A:Matrix (Bits (a+b)) (Bits b) ℂ=> A*ᵥbasisColumn w) hi
    _=aa (ag z)*ᵥ((U z:Op (Bits b))*ᵥbasisColumn w):=
      (Zap _ _ _).symm
    _=_:=by
      rw [h,Zbs]
      simp only [Zba,inclusionMatrix_mulVec_basisColumn]
end
section
open Matrix
open scoped ComplexConjugate
open BooleanPrograms
lemma Oj (N r:ℕ) (hN:0 < N) (j:Fin N) (x:Bits (N*r)):
    (nr N r hN j:Op (Bits (dX N r)))*ᵥ
      ak (ag x (fun _:Fin (qubits N+1)=> false))=
      ∑ i:Fin N,(dk (e5 j x) i) •
        ak (ag x (aM N i)):=by
  exact Fy
    (fun x=> kP N hN (e5 j x)) x (fun _=> false)
    (dk (e5 j x)) (aM N)
    (encodedNaturalPreparationUnitary_sum N hN _ (Px j x))
end
section
lemma Bx {A B:Type} [Fintype A] [Fintype B] (e:A ≃ B):
    a9 A=a9 B:=by
  unfold a9
  rw [ZcF e]
lemma VF {A B:Type} [Fintype A] [Fintype B]:
    a9 (A×B)=a9 A*a9 B:=by
  simp only [a9,ZaL,Zdn,Real.sqrt_mul (ZbU _),
    ZcZ,mul_inv_rev]
  exact mul_comm _ _
lemma OC {A B C V:Type} [Fintype A] [Fintype B] [Fintype C]
    [AddCommMonoid V] [Module ℂ V] (e:A×B ≃ C) (v:C → V):
    (∑ a:A,∑ b:B,(a9 A*a9 B) • v (e (a,b)))=
      ∑ c:C,a9 C • v c:=by
  rw [← VF,← Bx e]
  calc
    _=∑ p:A×B,a9 (A×B) • v (e p):=
      (Zbx (fun p:A×B=> a9 (A×B) • v (e p))).symm
    _=_:=e.sum_comp (fun c=> a9 (A×B) • v c)
end
section
lemma QI {N r:ℕ} (j:Fin N) (x:Bits (N*r)):
    (∑ i:Fin N,e5 j x i)=Zaa (ee j x):=by
  simp only [Fintype.card_subtype,Finset.card_filter,e5]
lemma Vp {N r:ℕ} (j:Fin N) (x:Bits (N*r)) (i:Fin N):
    dk (e5 j x) i=
      if i.val ≤ j.val ∧ cu x i=cu x j then a9 (ee j x) else 0:=by
  unfold dk
  rw [QI]
  by_cases hi:i.val ≤ j.val ∧ cu x i=cu x j
  · rw [if_pos hi,show e5 j x i=1 from if_pos hi]
    simp only [Zcx,one_div,Real.sqrt_inv,a9,Complex.ofReal_inv]
  · rw [if_neg hi,show e5 j x i=0 from if_neg hi]
    simp
end
section
open Matrix
lemma MR (N r:ℕ) (hN:0 < N) (j:Fin N) (x:Bits (N*r)):
    (nr N r hN j:Op (Bits (dX N r)))*ᵥ
      ak (ag x (fun _:Fin (qubits N+1)=> false))=
      ∑ i:ee j x,a9 (ee j x) •
        ak (ag x (aM N i.val)):=by
  rw [Oj]
  simp only [Vp,ite_smul,zero_smul]
  rw [← Zfo]
  exact ZeG (p:=fun i:Fin N=> i.val ≤ j.val ∧ cu x i=cu x j)
    (Finset.univ.filter (fun i:Fin N=> i.val ≤ j.val ∧ cu x i=cu x j))
    (by intro i;simp) (fun i=> a9 (ee j x) •
      ak (ag x (aM N i)))
end
section
lemma JY {N:ℕ} (r q:ℕ) (j:Fin N) (i:Fin (N*r)):
    eT r q j (i.castAdd q)=i.castAdd (ao N q):=by
  simp only [eT,Zbz,ZbB,
    finSumFinEquiv_symm_apply_castAdd,s9,Zas,Zbt]
lemma AN {N:ℕ} (r q:ℕ) (j:Fin N) (k:Fin q):
    eT r q j (k.natAdd (N*r))=(g7 N q j k).natAdd (N*r):=by
  simp only [eT,Zbz,ZbB,
    finSumFinEquiv_symm_apply_natAdd,s9,Zas,ZaP]
end
section
open Matrix
lemma CM {v w:ℕ} {I:Type} [Fintype I] (e:Fin v ↪ Fin w)
    (U:Op (Bits v)) (input:Bits w) (output:I → Bits w) (x:Bits v) (y:I → Bits v)
    (c:I → ℂ) (hin:∀ j,input (e j)=x j) (hout:∀ i j,output i (e j)=y i j)
    (henv:∀ (i:I) (j:aS e),output i j.val=input j.val)
    (h:U*ᵥbasisColumn x=∑ i,c i • ak (y i)):
    aP e U*ᵥbasisColumn input=∑ i,c i • ak (output i):=by
  let env:aS e → Bool:=fun j=> input j.val
  have hi:input=aJ e env x:=by
    apply (aU e).injective
    rw [aR]
    exact ZaA (funext hin) rfl
  have ho (i:I):output i=aJ e env (y i):=by
    apply (aU e).injective
    rw [aR]
    exact ZaA (funext (hout i)) (funext (henv i))
  rw [hi,w6 e env U x c y h]
  apply Zaj rfl
  intro i _
  rw [← ho i]
end
section
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
lemma Q9 {n:ℕ} (lam:Shape n) (mu:Shape (n+1)) (h:YoungEdge lam.val mu.val)
    (R:Fin (spechtDim lam)):
    bg mu (bT lam mu h R)=
      dc mu.property.1 (ba h ((aK lam).symm R)).val:=by
  simp only [bg,bT,Zbz,
    ZbB,Zah,cW,Zas]
lemma youngFiniteTableau_append_prefix {n:ℕ} (lam:Shape n) (mu:Shape (n+1)) (h:YoungEdge lam.val mu.val)
    (R:Fin (spechtDim lam)) (k:ℕ) (hk:k ≤ n):
    aQ (bg mu (bT lam mu h R)) k (by omega)=
      aQ (bg lam R) k hk:=by
  rw [Q9]
  exact RB h lam.property.1 mu.property.1 _ k hk
end
section
open Matrix
open scoped Matrix ComplexConjugate
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
lemma Sp (T:YoungTableau 0):T=emptyYoungTableau:=by
  apply ZaC
  funext i
  exact Zdw i
lemma LP (p:ds (@spechtDim 0)) (g:Zae (Fin 0)):
    b0 0 p g=1:=by
  have hg:g=1:=ZcR _ _
  have hPR:p.2.1=p.2.2:=Zak (by have h1:=p.2.1.isLt;have h2:=p.2.2.isLt;have hd:=wb p.1;omega)
  change bE (G:=Zae (Fin 0)) (spechtDim p.1)*
    (aX p.1 g:Op (Fin (spechtDim p.1))) p.2.1 p.2.2=_
  rw [hg,map_one]
  simp only [Zgh,Zbc,if_pos hPR,bE,
    wb,Zea,Zan,Nat.factorial_zero,Zcx,div_one,Real.sqrt_one,Zeg,mul_one]
end
section
open QAlgorithms.Papers.Independent.Renew46.P26
lemma x2 {N r q:ℕ} (x:Bits (N*r)) (array:Fin N → Bits q) (i:Fin (N*r)):
    bt x array (i.castAdd (ao N q))=x i:=ZaS i
lemma wX {N r q:ℕ} (x:Bits (N*r)) (array:Fin N → Bits q) (i:Fin (ao N q)):
    bt x array (i.natAdd (N*r))=
      aY q (ZaE N) emptyYoungTableau emptyYoungTableau array i:=ZaT i
lemma BS {N r q:ℕ} (x:Bits (N*r)) (array:Fin N → Bits q) (j:Fin N):
    (fun i=> bt x array (eT r q j i))=
      ag x (array j):=by
  funext i
  refine Zao (fun i=> ?_) (fun k=> ?_) i
  · rw [JY,x2]
    exact (congrFun (b4 x (array j)) i).symm
  · rw [AN,wX,gH]
    exact (congrFun (b3 x (array j)) k).symm
lemma H4 {N n q:ℕ} (hn:n ≤ N) (Q R:YoungTableau n)
    (array acx:Fin N → Bits q) (w:g_ N q):
    aY q hn Q R array (bc N q (.inr w))=
      aY q hn Q R acx (bc N q (.inr w)):=by
  rw [bu,bu]
  rcases w with p|(p|(p|(p|p))) <;> rfl
lemma stabilizerArenaPack_update_environment {N r q:ℕ} (x:Bits (N*r)) (array:Fin N → Bits q)
    (j:Fin N) (v:Bits q) (u:aS (eT r q j)):
    bt x (Zag array j v) u.val=bt x array u.val:=by
  have H:∀ i:Fin (a0 N r q),
      (∀ k,eT r q j k ≠ i) →
      bt x (Zag array j v) i=bt x array i:=by
    intro i
    refine Zao (fun c hu=> ?_) (fun c hu=> ?_) i
    · rw [x2,x2]
    · obtain ⟨w,rfl⟩:=(bc N q).surjective c
      cases w with
      | inl p=>
        obtain ⟨a,k⟩:=p
        by_cases ha:a=j
        · subst a
          exact Zcb (hu (k.natAdd (N*r)) (AN r q j k))
        · change bt x (Zag array j v) ((g7 N q a k).natAdd (N*r))=
            bt x array ((g7 N q a k).natAdd (N*r))
          rw [wX,wX,gH,gH,
            Zax ha]
      | inr w=>
        rw [wX,wX]
        exact H4 _ _ _ _ _ w
  exact H u.val u.property
end
section
end
section
open Matrix
lemma VM {a b w:ℕ} (e:Fin a⊕Fin b ≃ Fin w) (x:Bits a) (y:Bits b):
    (fun j=>gD e x y (f3 e j))=y:=by
  funext j
  simp only [gD,f3,Zbz,Function.Embedding.inr_apply,
    ZbB,Zah,ZaP]
lemma SE {a b w:ℕ} (e:Fin a⊕Fin b ≃ Fin w) (x:Bits a) (y z:Bits b):
    (fun j:aS (f3 e)=>gD e x y j.val)=
      (fun j:aS (f3 e)=>gD e x z j.val):=by
  funext j
  cases he:e.symm j.val with
  | inl k=>simp only [gD,he,Zbt]
  | inr k=>
    have hj:e (.inr k)=j.val:=by rw [←he,Zbu]
    exact (j.property k hj).elim
lemma OH {a b w:ℕ} (e:Fin a⊕Fin b ≃ Fin w) (x:Bits a) (y:Bits b):
    gD e x y=aJ (f3 e)
      (fun j:aS (f3 e)=>gD e x (fun _=>false) j.val) y:=by
  apply (aU (f3 e)).injective
  rw [aR]
  apply ZaA
  · exact VM e x y
  · exact SE e x y (fun _=>false)
lemma lifted_sumFrame_preparation {a b w:ℕ} {T:Type} [Fintype T]
    (e:Fin a⊕Fin b ≃ Fin w) (x:Bits a) (U:Op (Bits b)) (y:Bits b)
    (c:T → ℂ) (z:T → Bits b) (h:U*ᵥbasisColumn y=∑ t,c t •ak (z t)):
    aP (f3 e) U*ᵥbasisColumn (gD e x y)=
      ∑ t,c t •ak (gD e x (z t)):=by
  have hh:=w6 (f3 e)
    (fun j:aS (f3 e)=>gD e x (fun _=>false) j.val) U y c z h
  rw [←OH e x y] at hh
  refine hh.trans ?_
  apply Zaj rfl
  intro t _
  rw [←OH e x (z t)]
end
section
lemma wK {N m:ℕ} (t:Fin N) (j:InductionPhysicalIndex t.val m):
    aV (m:=m) t (kD t.val m j)=
      bc N (qubits m) (gS t j):=by
  simp only [aV,Zbz,ZbB,
    Zah,Zas]
lemma ME {N m:ℕ} (t:Fin N)
    (i:Fin t.val) (j:Fin (qubits m+qubits m)):
    aV (m:=m) t (rW t.val m (finProdFinEquiv (i,j)))=
      gM N (qubits m) (Zaz (ZaJ t.isLt) i) j:=by
  rw [rW,wK]
  simp only [gS,Zah,gM]
lemma Lv {N m:ℕ} (t:Fin N) (j:Fin (qubits m+qubits m)):
    aV (m:=m) t (kN t.val m j)=
      gM N (qubits m) t j:=by
  rw [kN,wK]
  rfl
lemma H8 {N m:ℕ} (t:Fin N) (j:Fin (nA t.val)):
    aV (m:=m) t (l0 t.val m j)=lC N (qubits m) t j:=by
  rw [l0,wK]
  rfl
lemma Kq {N m:ℕ} (t:Fin N) (j:Fin (nA t.val)):
    aV (m:=m) t (m9 t.val m j)=mX N (qubits m) t j:=by
  rw [m9,wK]
  rfl
lemma zT {N m:ℕ} (t:Fin N) (i:Fin N)
    (j:Fin (qubits m+qubits m))
    (hu:∀ k,aV (m:=m) t k≠gM N (qubits m) i j):
    t.val < i.val:=by
  by_contra hh
  have hi:i.val ≤ t.val:=by omega
  by_cases he:i=t
  · subst i
    exact hu _ (Lv t j)
  · have hlt:i.val < t.val:=by
      have hv:i.val≠t.val:=fun h=> he (Zak h)
      omega
    have hh:=ME (m:=m) t ⟨i.val,hlt⟩ j
    have hc:Zaz (ZaJ t.isLt) (⟨i.val,hlt⟩:Fin t.val)=i:=Zak rfl
    rw [hc] at hh
    exact hu _ hh
lemma I9 {N m:ℕ} (t i:Fin N) (j:Fin 2)
    (hu:∀ k,aV (m:=m) t k≠k4 N (qubits m) i j):i≠t:=by
  intro he
  subst i
  fin_cases j
  · exact hu _ (wK t (.inl 0))
  · exact hu _ (wK t (.inr (.inr (.inl 0))))
lemma y3 {N m:ℕ} (t i:Fin N) (j:Fin ((i.val+1)*(i.val+1)))
    (hu:∀ k,aV (m:=m) t k≠lC N (qubits m) i j):i≠t:=by
  intro he
  subst i
  exact hu _ (H8 t j)
lemma zB {N m:ℕ} (t i:Fin N) (j:Fin ((i.val+1)*(i.val+1)))
    (hu:∀ k,aV (m:=m) t k≠mX N (qubits m) i j):i≠t:=by
  intro he
  subst i
  exact hu _ (Kq t j)
lemma FN {N m:ℕ} (t:Fin N)
    (j:Fin (ay (t.val+1))):
    aV (m:=m) t (kD t.val m
      (.inr (.inr (.inr (.inl (.inr j))))))=nH N (qubits m) t j:=by
  rw [wK]
  rfl
end
section
end
section
open Matrix
open scoped Matrix ComplexConjugate
end
section
end
section
set_option maxHeartbeats 800000
open Matrix
open scoped Matrix ComplexConjugate
end
section
end
section
open Matrix
end
section
open Matrix
lemma Nz (N r:ℕ) (hN:0 < N) (j:Fin N) (x:Bits (N*r))
    (array:Fin N → Bits (qubits N+1)) (hj:array j=fun _=> false):
    (lj N r hN j:Op (Bits (a0 N r (qubits N+1))))*ᵥ
      ak (bt x array)=
      ∑ i:ee j x,a9 (ee j x) •
        ak (bt x (Zag array j (aM N i.val))):=by
  have hin (k:Fin (N*r+(qubits N+1))):
      bt x array (eT r (qubits N+1) j k)=
        ag x (fun _:Fin (qubits N+1)=> false) k:=by
    simpa only [hj] using congrFun (BS x array j) k
  have hout (i:ee j x) (k:Fin (N*r+(qubits N+1))):
      bt x (Zag array j (aM N i.val))
        (eT r (qubits N+1) j k)=
      ag x (aM N i.val) k:=by
    simpa only [ZaK] using congrFun
      (BS x (Zag array j (aM N i.val)) j) k
  exact CM (eT r (qubits N+1) j)
    (nr N r hN j:Op (Bits (dX N r)))
    (bt x array)
    (fun i:ee j x=> bt x (Zag array j (aM N i.val)))
    (ag x (fun _:Fin (qubits N+1)=> false))
    (fun i:ee j x=> ag x (aM N i.val))
    (fun _=> a9 (ee j x)) hin hout
    (fun i u=> stabilizerArenaPack_update_environment x array j (aM N i.val) u)
    (MR N r hN j x)
end
section
lemma zJ {N:ℕ} (q:ℕ) (t:Fin N) (i:Fin t.val) (j:Fin q):
    fD q t ((finProdFinEquiv (i,j)).castAdd q)=
      g7 N q (Zaz (ZaJ t.isLt) i) j:=by
  have he:ZaI (by ring:t.val*q+q=(t.val+1)*q) ((finProdFinEquiv (i,j)).castAdd q)=
      finProdFinEquiv (i.castSucc,j):=by
    apply Zak
    simp only [ZdL,Zei,finProdFinEquiv_apply_val,Zeq]
  change g7 N q
    (Zaz (Zbk t.isLt) (finProdFinEquiv.symm
      (ZaI (by ring:t.val*q+q=(t.val+1)*q) ((finProdFinEquiv (i,j)).castAdd q))).1)
    (finProdFinEquiv.symm (ZaI (by ring:t.val*q+q=(t.val+1)*q) ((finProdFinEquiv (i,j)).castAdd q))).2=_
  rw [he,Zah]
  rfl
lemma zj {N:ℕ} (q:ℕ) (t:Fin N) (j:Fin q):
    fD q t (j.natAdd (t.val*q))=g7 N q t j:=by
  have he:ZaI (by ring:t.val*q+q=(t.val+1)*q) (j.natAdd (t.val*q))=
      finProdFinEquiv (Zal t.val,j):=by
    apply Zak
    simp only [ZdL,Zdr,finProdFinEquiv_apply_val,Zdx]
    ring
  change g7 N q
    (Zaz (Zbk t.isLt) (finProdFinEquiv.symm
      (ZaI (by ring:t.val*q+q=(t.val+1)*q) (j.natAdd (t.val*q)))).1)
    (finProdFinEquiv.symm (ZaI (by ring:t.val*q+q=(t.val+1)*q) (j.natAdd (t.val*q)))).2=_
  rw [he,Zah]
  rfl
lemma MF {N:ℕ} (q:ℕ) (t i:Fin N) (j:Fin q)
    (hu:∀ k,fD q t k≠g7 N q i j):t.val < i.val:=by
  by_contra hh
  have hi:i.val ≤ t.val:=by omega
  by_cases he:i=t
  · subst i
    exact hu _ (zj q t j)
  · have hlt:i.val < t.val:=by have hne:i.val≠t.val:=fun h=>he (Zak h);omega
    have hr:=zJ q t ⟨i.val,hlt⟩ j
    have hc:Zaz (ZaJ t.isLt) (⟨i.val,hlt⟩:Fin t.val)=i:=Zak rfl
    rw [hc] at hr
    exact hu _ hr
end
section
open BooleanPrograms
lemma Tx (n q:ℕ) (p:Fin (n+1)×Zae (Fin n)):
    mS n q (gn n q p)=au q p.1.val:=by
  funext j
  simp only [mS,gn,ZaT]
lemma Uw (n q:ℕ) (p:Fin (n+1)×Zae (Fin n)) (a:Fin n):
    oN n q (gn n q p) a=au q (p.2 a).val:=by
  funext j
  simp only [oN,gn,ZaS,Zah]
end
section
@[simp] lemma Hz (n:ℕ) (g:Zae (Fin (n+1))):
    j3 (n+1) g (Zal n)=((bY n).symm g).1:=by
  simp only [j3,Fin.lastCases_last]
@[simp] lemma FC (n:ℕ) (g:Zae (Fin (n+1))) (i:Fin n):
    j3 (n+1) g i.castSucc=
      j3 n ((bY n).symm g).2 i:=by
  simp only [j3,Fin.lastCases_castSucc]
end
section
open BooleanPrograms
lemma lehmerPrefixArray_zero {N:ℕ} (q:ℕ) (g:Zae (Fin 0)) (tail:Fin N → Bits q):
    f6 q 0 (ZaE N) g tail=tail:=by
  funext i
  simp only [f6,ZfC,dif_neg (id:¬False)]
lemma Ww {N:ℕ} (q:ℕ) (tail:Fin N → Bits q):f1 q 0 tail=tail:=by
  funext i
  simp only [f1,ZfC,if_false]
lemma lehmerPrefixArray_succ {N:ℕ} (q n:ℕ) (hn:n+1 ≤ N)
    (g:Zae (Fin (n+1))) (tail:Fin N → Bits q):
    f6 q (n+1) hn g tail=
      f6 q n (by omega) ((bY n).symm g).2
        (Zag tail ⟨n,by omega⟩ (au q ((bY n).symm g).1.val)):=by
  funext i
  by_cases hi:i.val < n
  · simp only [f6,dif_pos hi,dif_pos (by omega:i.val < n+1)]
    exact congrArg (fun v:Fin (i.val+1)=> au q v.val)
      (FC n g ⟨i.val,hi⟩)
  · by_cases he:i.val=n
    · have hi':i=(⟨n,by omega⟩:Fin N):=Zak he
      rw [hi']
      simp only [f6,Zda,dif_pos,lt_self_iff_false,dif_neg (id:¬False),ZaK]
      exact congrArg (fun v:Fin (n+1)=> au q v.val) (Hz n g)
    · have hi':¬i.val < n+1:=by omega
      have hne:i≠(⟨n,by omega⟩:Fin N):=fun h=> he (congrArg ZaV h)
      simp only [f6,dif_neg hi,dif_neg hi',Zax hne]
lemma clearPrefixArray_succ {N:ℕ} (q n:ℕ) (hn:n+1 ≤ N) (tail:Fin N → Bits q) (v:Bits q):
    Zag (f1 q n (Zag tail ⟨n,by omega⟩ v))
      ⟨n,by omega⟩ (fun _=> false)=f1 q (n+1) tail:=by
  funext i
  by_cases hi:i.val=n
  · have he:i=(⟨n,by omega⟩:Fin N):=Zak hi
    rw [he]
    simp only [ZaK,f1,Zda,if_true]
  · have hne:i≠(⟨n,by omega⟩:Fin N):=fun h=> hi (congrArg ZaV h)
    have adg:i.val < n ↔ i.val < n+1:=by omega
    simp only [Zax hne,f1,adg]
lemma Tz {N:ℕ} (q n:ℕ) (hn:n+1 ≤ N) (tail:Fin N → Bits q) (v:Bits q):
    f1 q n (Zag tail ⟨n,by omega⟩ v) ⟨n,by omega⟩=v:=by
  simp only [f1,lt_self_iff_false,if_false,ZaK]
end
section
set_option maxHeartbeats 600000
open BooleanPrograms
lemma I_ {N:ℕ} (q:ℕ) (t:Fin N)
    (g:Zae (Fin (t.val+1))) (tail:Fin N → Bits q):
    (fun j=> aY q (ZaE N) emptyYoungTableau emptyYoungTableau
      (aN q (t.val+1) (Zbk t.isLt) g tail) (fD q t j))=
      fS t.val q g:=by
  funext j
  refine Zao (fun k=> ?_) (fun b=> ?_) j
  · obtain ⟨⟨i,b⟩,rfl⟩:=(finProdFinEquiv:Fin t.val×Fin q ≃ _).surjective k
    rw [zJ,gH]
    change _=oN t.val q (fS t.val q g) i b
    rw [F5]
    simp only [aN,Zdb,dif_pos (by omega:i.val < t.val+1)]
    rfl
  · rw [zj,gH]
    change _=mS t.val q (fS t.val q g) b
    rw [zF]
    simp only [aN,dif_pos (Zda t.val)]
    rfl
lemma H_ {N:ℕ} (q:ℕ) (t:Fin N)
    (g:Zae (Fin (t.val+1))) (tail:Fin N → Bits q):
    (fun j=> aY q (ZaE N) emptyYoungTableau emptyYoungTableau
      (aN q t.val (ZaJ t.isLt) ((bY t.val).symm g).2
        (Zag tail t (au q ((bY t.val).symm g).1.val)))
      (fD q t j))=gn t.val q ((bY t.val).symm g):=by
  funext j
  refine Zao (fun k=> ?_) (fun b=> ?_) j
  · obtain ⟨⟨i,b⟩,rfl⟩:=(finProdFinEquiv:Fin t.val×Fin q ≃ _).surjective k
    rw [zJ,gH]
    change _=oN t.val q (gn t.val q ((bY t.val).symm g)) i b
    rw [Uw]
    simp only [aN,Zdb,dif_pos i.isLt]
  · rw [zj,gH]
    change _=mS t.val q (gn t.val q ((bY t.val).symm g)) b
    rw [Tx]
    simp only [aN,lt_self_iff_false,dif_neg (id:¬False),ZaK]
lemma H9 {N:ℕ} (q:ℕ) (t:Fin N)
    (g:Zae (Fin (t.val+1))) (tail:Fin N → Bits q)
    (u:aS (fD q t)):
    aY q (ZaE N) emptyYoungTableau emptyYoungTableau
      (aN q (t.val+1) (Zbk t.isLt) g tail) u.val=
    aY q (ZaE N) emptyYoungTableau emptyYoungTableau
      (aN q t.val (ZaJ t.isLt) ((bY t.val).symm g).2
        (Zag tail t (au q ((bY t.val).symm g).1.val))) u.val:=by
  obtain ⟨j,hj⟩:=(bc N q).surjective u.val
  have hu:∀ k,fD q t k≠bc N q j:=by
    rw [hj]
    exact u.property
  rw [← hj,bu,bu]
  rcases j with ⟨i,b⟩|w
  · have ht:=MF q t i b hu
    have h1:¬i.val < t.val+1:=by omega
    have h2:¬i.val < t.val:=by omega
    have hne:i≠t:=fun h=> by have he:=congrArg ZaV h;omega
    simp only [a_,aN,dif_neg h1,dif_neg h2,Zax hne]
  · rcases w with ⟨i,b⟩|(⟨i,b⟩|(⟨i,b⟩|(⟨i,b⟩|⟨i,b⟩))) <;> rfl
end
section
open Matrix
open scoped Matrix ComplexConjugate
lemma AY {N:ℕ} (q:ℕ) (t:Fin N) (hq:t.val+1 ≤ 2^q)
    (g:Zae (Fin (t.val+1))) (tail:Fin N → Bits q):
    (fX q t:Op (Bits (ao N q)))*ᵥ
      ak (aY q (ZaE N) emptyYoungTableau emptyYoungTableau
        (aN q (t.val+1) (Zbk t.isLt) g tail))=
      ak (aY q (ZaE N) emptyYoungTableau emptyYoungTableau
        (aN q t.val (ZaJ t.isLt) ((bY t.val).symm g).2
          (Zag tail t (BooleanPrograms.constantWord q ((bY t.val).symm g).1.val)))):=by
  change (ah (fT (fD q t) (nK t.val q)):
    Op (Bits (ao N q)))*ᵥ_=_
  rw [de]
  apply congrArg ak
  apply (aU (fD q t)).injective
  rw [gN]
  apply ZaA
  · exact (congrArg (nK t.val q) (I_ q t g tail)).trans
      ((Pu t.val q hq g).trans (H_ q t g tail).symm)
  · funext u
    exact H9 q t g tail u
end
section
lemma WB {A:Type} [DecidableEq A]:Zcd (ak (a:=A)):=by
  intro x y h
  by_contra hne
  have hh:=congrFun h x
  simp only [ak,if_pos rfl,if_neg hne] at hh
  exact one_ne_zero hh
lemma S3 {v w:ℕ} (e:Fin v ↪ Fin w) (p:Bits v ≃ Bits v)
    (hp:Zfs p):Zfs (fT e p):=by
  intro x
  apply (aU e).injective
  rw [gN,gN]
  exact ZaA (hp _) rfl
end
section
open Matrix
open BooleanPrograms
lemma Jb {N:ℕ} (q:ℕ) (t:Fin N) (hq:t.val+1 ≤ 2^q)
    (i:Fin (t.val+1)) (h:Zae (Fin t.val)) (tail:Fin N → Bits q):
    (fX q t:Op (Bits (ao N q)))*ᵥ
      ak (aY q (ZaE N) emptyYoungTableau emptyYoungTableau
        (aN q t.val (ZaJ t.isLt) h (Zag tail t (au q i.val))))=
      ak (aY q (ZaE N) emptyYoungTableau emptyYoungTableau
        (aN q (t.val+1) (Zbk t.isLt) (bY t.val (i,h)) tail)):=by
  let P:=fT (fD q t) (nK t.val q)
  have hinv:Zfs P:=S3 _ _ (t9 t.val q)
  have H:=AY q t hq (bY t.val (i,h)) tail
  rw [(bY t.val).symm_apply_apply] at H
  change (ah P:Op (Bits (ao N q)))*ᵥ_=_ at H
  rw [de] at H
  have hp:=WB H
  change (ah P:Op (Bits (ao N q)))*ᵥ_=_
  rw [de,← hp,hinv]
end
section
open Matrix
open scoped Matrix ComplexConjugate
end
section
open Matrix
open scoped Matrix ComplexConjugate
end
section
open Matrix
open scoped Matrix ComplexConjugate
end
section
open Matrix
open scoped Matrix ComplexConjugate
end
section
open Matrix
open scoped Matrix ComplexConjugate
end
section
open Matrix
lemma Xp {a b:ℕ} (x:Bits a) (y:Bits b):
    gD (finSumFinEquiv:Fin a⊕Fin b ≃ Fin (a+b)) x y=Zao x y:=by
  funext i
  refine Zao (fun j=> ?_) (fun j=> ?_) i
  · simp only [gD,finSumFinEquiv_symm_apply_castAdd,Zbt,ZaS]
  · simp only [gD,finSumFinEquiv_symm_apply_natAdd,ZaP,ZaT]
lemma SD (a b:ℕ):
    f3 (finSumFinEquiv:Fin a⊕Fin b ≃ Fin (a+b))=fZ a b:=by
  apply ZbT
  intro j
  rfl
lemma RK {a b:ℕ} {I:Type} [Fintype I] (U:Op (Bits b))
    (x:Bits a) (y:Bits b) (c:I → ℂ) (z:I → Bits b)
    (h:U*ᵥbasisColumn y=∑ i,c i • ak (z i)):
    aP (fZ a b) U*ᵥbasisColumn (Zao x y)=
      ∑ i,c i • ak (Zao x (z i)):=by
  simpa only [Xp,SD] using
    lifted_sumFrame_preparation (finSumFinEquiv:Fin a⊕Fin b ≃ Fin (a+b)) x U y c z h
lemma Qj {a b:ℕ} (U:Op (Bits b)) (x:Bits a) (y z:Bits b)
    (h:U*ᵥbasisColumn y=ak z):
    aP (fZ a b) U*ᵥbasisColumn (Zao x y)=ak (Zao x z):=by
  have H:=RK U x y (fun _:Unit=> (1:ℂ)) (fun _:Unit=> z) (by simpa using h)
  simpa using H
end
section
open Matrix
open BooleanPrograms
lemma P9 {N:ℕ} (r q:ℕ) (t:Fin N) (hq:t.val+1 ≤ 2^q)
    (x:Bits (N*r)) (i:Fin (t.val+1)) (h:Zae (Fin t.val)) (tail:Fin N → Bits q):
    (kY r q t:Op (Bits (a0 N r q)))*ᵥ
      ak (bt x
        (aN q t.val (ZaJ t.isLt) h (Zag tail t (au q i.val))))=
      ak (bt x
        (aN q (t.val+1) (Zbk t.isLt) (bY t.val (i,h)) tail)):=by
  exact Qj (fX q t:Op (Bits (ao N q))) x _ _
    (Jb q t hq i h tail)
end
section
lemma Fj {A:Type} (color:Fin 0 → A):Zaa (cL color)=1:=by
  letI:Subsingleton (cL color):=⟨fun g h=> ZaC (ZcU (fun i=> Zdw i))⟩
  exact Fintype.card_ofSubsingleton _
end
section
open Matrix
lemma O3 {N:ℕ} (q:ℕ) (g:Zae (Fin 0)) (tail:Fin N → Bits q):
    aN q 0 (ZaE N) g tail=tail:=by
  funext i
  simp only [aN,ZfC,dif_neg (id:¬False)]
lemma P7 {N r q:ℕ} (x:Bits (N*r)):
    jS (q:=q) x 0 (ZaE N)=ak (bt x (fun _ _=> false)):=by
  unfold jS
  simp only [O3,a9,Fj,Zcx,Real.sqrt_one,
    Zeg,inv_one,one_smul,Zci,ZbY,Fj,one_nsmul]
lemma Lb {N q m:ℕ} (hm:m < N) (g:Zae (Fin m)):
    aN q m hm.le g (fun _ _=> false) ⟨m,hm⟩=fun _=> false:=by
  unfold aN
  rw [dif_neg (lt_irrefl _)]
end
section
lemma RD {N r:ℕ} {V:Type} [AddCommMonoid V] [Module ℂ V]
    (x:Bits (N*r)) (m:ℕ) (hm:m < N) (v:Zae (Fin (m+1)) → V):
    (∑ h:cL (mr x m hm.le),
      ∑ i:ee (⟨m,hm⟩:Fin N) x,
        (a9 (cL (mr x m hm.le))*
          a9 (ee (⟨m,hm⟩:Fin N) x)) •
          v (bY m (⟨i.val.val,ZfD i.property.1⟩,h.val)))=
      ∑ g:cL (mr x (m+1) (Zbk hm)),
        a9 (cL (mr x (m+1) (Zbk hm))) • v g.val:=by
  exact OC (prefixColorStabilizerEquiv x m hm) (fun g=> v g.val)
end
section
lemma GG {N q m:ℕ} (hm:m ≤ N) (g:Zae (Fin m))
    (tail:Fin N → Bits q) (j:Fin N) (hj:m ≤ j.val) (v:Bits q):
    Zag (aN q m hm g tail) j v=
      aN q m hm g (Zag tail j v):=by
  funext i
  by_cases hi:i=j
  · subst i
    rw [ZaK]
    unfold aN
    rw [dif_neg (by omega),ZaK]
  · rw [Zax hi]
    unfold aN
    split_ifs <;> first | rfl | exact (Zax hi _ _).symm
end
section
open Matrix
open BooleanPrograms
lemma Hr {N r:ℕ} (hN:0 < N) (x:Bits (N*r)) (m:ℕ) (hm:m < N)
    (g:Zae (Fin m)) (i:ee (⟨m,hm⟩:Fin N) x):
    (kY r (qubits N+1) (⟨m,hm⟩:Fin N):Op (Bits (a0 N r (qubits N+1))))*ᵥ
      ak (bt x (Zag
        (aN (qubits N+1) m hm.le g (fun _ _=> false)) ⟨m,hm⟩ (aM N i.val)))=
      ak (bt x (aN (qubits N+1) (m+1) (Zbk hm)
        (bY m (⟨i.val.val,ZfD i.property.1⟩,g)) (fun _ _=> false))):=by
  rw [GG hm.le g (fun _ _=> false) (⟨m,hm⟩:Fin N) le_rfl]
  exact P9 r (qubits N+1) (⟨m,hm⟩:Fin N) (rL (⟨m,hm⟩:Fin N)) x
    ⟨i.val.val,ZfD i.property.1⟩ g (fun _ _=> false)
lemma P8 {N r:ℕ} (hN:0 < N) (x:Bits (N*r)) (m:ℕ) (hm:m < N):
    (kY r (qubits N+1) (⟨m,hm⟩:Fin N):Op (Bits (a0 N r (qubits N+1))))*ᵥ
      ((lj N r hN ⟨m,hm⟩:Op (Bits (a0 N r (qubits N+1))))*ᵥ
        jS (q:=qubits N+1) x m hm.le)=
      jS (q:=qubits N+1) x (m+1) (Zbk hm):=by
  have ady:(lj N r hN ⟨m,hm⟩:Op (Bits (a0 N r (qubits N+1))))*ᵥ
      jS (q:=qubits N+1) x m hm.le=
      ∑ g:cL (mr x m hm.le),
        a9 (cL (mr x m hm.le)) •
          ∑ i:ee (⟨m,hm⟩:Fin N) x,a9 (ee (⟨m,hm⟩:Fin N) x) •
            ak (bt x (Zag
              (aN (qubits N+1) m hm.le g.val (fun _ _=> false)) ⟨m,hm⟩ (aM N i.val))):=by
    unfold jS
    rw [Zbs]
    apply Zaj rfl
    intro g hg
    rw [Zba,Nz N r hN ⟨m,hm⟩ x _ (Lb hm g.val)]
  rw [ady,Zbs]
  simp only [Zba,Zbs,ZcJ,smul_smul]
  have H:=RD x m hm (fun g=> ak (bt x
    (aN (qubits N+1) (m+1) (Zbk hm) g (fun _ _=> false))))
  calc
    _=∑ g:cL (mr x m hm.le),
        ∑ i:ee (⟨m,hm⟩:Fin N) x,
          (a9 (cL (mr x m hm.le))*a9 (ee (⟨m,hm⟩:Fin N) x)) •
            ak (bt x (aN (qubits N+1) (m+1) (Zbk hm)
              (bY m (⟨i.val.val,ZfD i.property.1⟩,g.val)) (fun _ _=> false))):=by
      apply Zaj rfl
      intro g hg
      apply Zaj rfl
      intro i hi
      rw [Hr hN x m hm g.val i]
    _=_:=H
end
section
open Matrix
lemma BP {A:Type} [Fintype A] [DecidableEq A] (U V:Zab A ℂ) (x:A → ℂ):
    ((U*V:Zab A ℂ):Op A)*ᵥx=(U:Op A)*ᵥ((V:Op A)*ᵥx):=by
  exact (Zap x (U:Op A) (V:Op A)).symm
end
section
open Matrix
lemma JZ (N r:ℕ) (hN:0 < N) (x:Bits (N*r))
    (m:ℕ) (hm:m ≤ N):
    (fp N r hN m hm:Op (Bits (a0 N r (qubits N+1))))*ᵥ
      ak (bt x (fun _ _=> false))=
        jS (q:=qubits N+1) x m hm:=by
  induction m with
  | zero=>
    change (1:Op (Bits (a0 N r (qubits N+1))))*ᵥ_=_
    rw [ZbW,P7]
  | succ m ih=>
    have hlt:m < N:=by omega
    have hU:fp N r hN (m+1) hm=
        kY r (qubits N+1) (⟨m,hlt⟩:Fin N)*
          lj N r hN ⟨m,hlt⟩*fp N r hN m hlt.le:=rfl
    rw [hU,BP,ih hlt.le,BP]
    exact P8 hN x m hlt
end
section
open Matrix
open QAlgorithms.Papers.Independent.Renew46.P26 BooleanPrograms
attribute [-simp] Fin.natAdd_eq_addNat BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma CZ {n q:ℕ} (a:Fin n → Bits q) (w:g_ n q):
    aY q (ZaE n) emptyYoungTableau emptyYoungTableau a
      (bc n q (.inr w))=false:=by
  rw [bu]
  rcases w with w|(w|(w|(w|w))) <;> simp [a_]
lemma Bf {n r q:ℕ} (y beta:Bits (n*r))
    (R g tmp:Bits (n*q)) (i:Fin (a0 n r q)):
    bw y R beta g (fun _=> false) tmp (d2 n r q i)=
      bt beta (cu g) i:=by
  obtain ⟨i,rfl⟩:=finSumFinEquiv.surjective i
  cases i with
  | inl i=>
    simp [d2,kb,bw,aI,
      uy,fy,x2]
  | inr i=>
    obtain ⟨i,rfl⟩:=(bc n q).surjective i
    cases i with
    | inl p=>
      simp [d2,kb,bw,aI,
        te,fy,wX,bu,a_,cu]
    | inr w=>
      simp [d2,kb,bw,aI,
        qH,fy,wX,CZ]
lemma Eu {n r q:ℕ} (y beta:Bits (n*r))
    (R g h tmp:Bits (n*q)) (j:aS (d2 n r q)):
    bw y R beta g (fun _=> false) tmp j.val=
      bw y R beta h (fun _=> false) tmp j.val:=by
  obtain ⟨w,hw⟩:=(Zaf (o9 n r q)).surjective j.val
  have hj:=j.property
  rw [← hw] at hj ⊢
  rcases w with i|(i|(i|(i|(i|i))))
  · simp only [bw,aI,ZaQ,Zah,fy,Zbt,ZaP]
  · simp only [bw,aI,ZaQ,Zah,fy,Zbt,ZaP]
  · exact Zcb (hj (i.castAdd (ao n q)) (by
      simp [d2,kb,uy]))
  · exact Zcb (hj ((bc n q (.inl (finProdFinEquiv.symm i))).natAdd (n*r)) (by
      simp [d2,kb,te]
      exact finProdFinEquiv.apply_symm_apply i))
  · exact Zcb (hj ((bc n q (.inr i)).natAdd (n*r)) (by
      simp [d2,kb,qH]))
  · simp only [bw,aI,ZaQ,Zah,fy,Zbt,ZaP]
lemma NA (n r:ℕ) (hn:0 < n) (beta:Bits (n*r)):
    (fp n r hn n le_rfl:Op (Bits (a0 n r (qubits n+1))))*ᵥ
      ak (bt beta (fun _ _=> false))=
    ∑ g:cL (cu beta),a9 (cL (cu beta)) •
      ak (bt beta (fun i=> au (qubits n+1) (g.val i).val)):=by
  rw [JZ]
  change (∑ g:cL (cu beta),a9 (cL (cu beta)) •
    ak (bt beta (aN (qubits n+1) n le_rfl g.val (fun _ _=> false))))=_
  apply Zaj rfl
  intro g _
  congr 3
  funext i
  simp only [aN,dif_pos i.isLt]
end
section
namespace BooleanPrograms
attribute [-simp] bool_false bool_true
lemma Uc {N q L:ℕ} (a:Fin N×Fin L → Bool) (j:Fin N) (hq:N ≤ 2^q):
    qV a (fun k:Fin q=>Zay j.val k.val)=(fun t=>a (j,t)):=by
  funext t
  unfold qV
  rw [Zbw j]
  · rw [show mZ (fun k:Fin q=>Zay j.val k.val)
      (fun k:Fin q=>Zay j.val k.val)=true from (kR _ _).mpr rfl]
    rfl
  · intro k hk hkj
    have hn:¬mZ (fun t:Fin q=>Zay j.val t.val)
        (fun t:Fin q=>Zay k.val t.val)=true:=by
      intro he
      have hval:=congrArg af ((kR _ _).mp he)
      rw [dL (j.isLt.trans_le hq),dL (k.isLt.trans_le hq)] at hval
      exact hkj (Zak hval.symm)
    exact if_neg hn
  · simp
end BooleanPrograms
end
section
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma xy (n q:ℕ) (hq:n ≤ 2^q) (g:Zae (Fin n)) (i:Fin n):
    cu (aW n q hq g) i=au q (g i).val:=by
  funext k
  exact qm (fun i=> au q (g i).val) i k
lemma O4 {n q:ℕ} (z:Bits (n*q+n*q)) (i:Fin n):
    cu (iW z) i=qV
      (fun a:Fin n×Fin q=> z ((finProdFinEquiv a).castAdd (n*q)))
      (fun k:Fin q=> z ((finProdFinEquiv (i,k)).natAdd (n*q))):=by
  funext k
  unfold cu iW
  rw [Zah]
lemma permutationArrayProduct_correct (n q:ℕ) (hq:n ≤ 2^q) (g h:Zae (Fin n)):
    iW (Zao (aW n q hq g) (aW n q hq h))=
      aW n q hq (g*h):=by
  apply lu
  intro i
  rw [O4]
  simp only [ZaS,ZaT]
  change qV (fun a:Fin n×Fin q=> cu (aW n q hq g) a.1 a.2)
    (cu (aW n q hq h) i)=_
  simp only [xy]
  exact Uc (fun a:Fin n×Fin q=> au q (g a.1).val a.2) (h i) hq
end
section
open BooleanPrograms QAlgorithms.Papers.Independent.Renew46.P26
lemma PS {n r q:ℕ} (hq:n ≤ 2^q) (y beta:Bits (n*r)) (R tmp:Bits (n*q))
    (g:Zae (Fin n)):
    uO y beta R tmp
      (aY q (ZaE n) emptyYoungTableau emptyYoungTableau (fun i=> au q (g i).val))=
      bw y R beta (aW n q hq g) (fun _=> false) tmp:=by
  funext j
  obtain ⟨w,rfl⟩:=(Zaf (o9 n r q)).surjective j
  rw [l9]
  simp only [bw,aI,ZaQ,Zah]
  rcases w with i|(i|(i|(i|(i|i))))
  · rfl
  · rfl
  · rfl
  · obtain ⟨⟨a,b⟩,rfl⟩:=(finProdFinEquiv:Fin n×Fin q ≃ _).surjective i
    simp only [gb,ZaQ,Zah,ZaP,Zbt,
      bu,a_,fy,aW,Zas,
      gB,Zah]
  · exact CZ _ i
  · rfl
end
section
open Matrix
open scoped Matrix ComplexConjugate
open BooleanPrograms
lemma Ej (N q n:ℕ) (hn:n ≤ N):
    en N q n hn=
      (ZbF (fun t:Fin n=> fX q (Zaz hn t))).prod:=by
  induction n with
  | zero=> simp only [en,Zfz,ZbN]
  | succ n ih=>
    change en N q n (by omega)*fX q (⟨n,by omega⟩:Fin N)=_
    rw [ZfA,ZfB,Zdm,ZeF,ih (by omega)]
    rfl
lemma GW (N q:ℕ):
    en N q N le_rfl=
      ((ZeA N).map (fun t=> fX q t)).prod:=by
  rw [Ej,List.ofFn_eq_map]
  rfl
lemma Lx {N:ℕ} (q:ℕ) (hq:N ≤ 2^q)
    (n:ℕ) (hn:n ≤ N) (g:Zae (Fin n)) (tail:Fin N → Bits q):
    (en N q n hn:Op (Bits (ao N q)))*ᵥ
      ak (aY q (ZaE N) emptyYoungTableau emptyYoungTableau
        (aN q n hn g tail))=
      ak (aY q (ZaE N) emptyYoungTableau emptyYoungTableau
        (f6 q n hn g tail)):=by
  induction n generalizing tail with
  | zero=>
    have hzero:aN q 0 (ZaE N) g tail=tail:=by
      funext i
      simp only [aN,ZfC,dif_neg (id:¬False)]
    change (1:Op (Bits (ao N q)))*ᵥ_=_
    rw [ZbW,hzero,lehmerPrefixArray_zero]
  | succ n ih=>
    let t:Fin N:=⟨n,by omega⟩
    let tail':=Zag tail t (au q ((bY n).symm g).1.val)
    let C:Op (Bits (ao N q)):=en N q n (by omega)
    let D:Op (Bits (ao N q)):=fX q t
    let seed:=fun a:Fin N → Bits q=> ak
      (aY q (ZaE N) emptyYoungTableau emptyYoungTableau a)
    have hfirst:(en N q (n+1) hn:Op (Bits (ao N q)))*ᵥ
        seed (aN q (n+1) hn g tail)=
        C*ᵥseed (aN q n (by omega) ((bY n).symm g).2 tail'):=by
      change (C*D)*ᵥ_=_
      rw [← Zap]
      exact congrArg (fun x:Bits (ao N q) → ℂ=> C*ᵥx)
        (AY q t (hn.trans hq) g tail)
    have hlast:=congrArg seed (lehmerPrefixArray_succ q n hn g tail).symm
    exact hfirst.trans ((ih (by omega) ((bY n).symm g).2 tail').trans hlast)
end
section
open Matrix
open scoped Matrix ComplexConjugate
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
end
section
lemma zh {a:Type} {w:ℕ} (e:a ≃ Fin w) (src:a → Option a)
    (x:RandomDimReduction.Channel.Bits w) (i:a):
    ja (rp e src) x (e i)=
      match src i with | none=> x (e i) | some j=> ZaG (x (e i)) (x (e j)):=by
  unfold ja
  rw [reindexWireSource_at]
  cases src i <;> rfl
end
section
open Matrix
open scoped Matrix ComplexConjugate
lemma yr {N q:ℕ} (t:Fin N)
    (x:Bits (ao N q)) (i:tF N q):
    bK (q:=q) t x (bc N q i)=
      match gO (q:=q) t i with
        | none=> x (bc N q i)
        | some j=> ZaG (x (bc N q i)) (x (bc N q j)):=
by
  change ja (rp (bc N q)
    (gO (q:=q) t)) x (bc N q i)=_
  convert zh (bc N q) (gO (q:=q) t) x i using 1
  all_goals
    cases h:gO (q:=q) t i <;> simp only [h]
end
section
open QAlgorithms.Papers.Independent.Renew46.P26
lemma IT {n:ℕ} (T:YoungTableau n) (k:ℕ) (hk:k ≤ n) (he:k=n):
    tableauShape (aQ T k hk)=tableauShape T:=by
  subst k
  rw [xe]
lemma B4 {n:ℕ} (T:YoungTableau n) (r c:Fin (n+1))
    (h:¬(r.val < n ∧ c.val < n)):
    al (diagramHookGrid (n+1) (tableauShape T)) (finProdFinEquiv (r,c))=false:=by
  have hnot:(r.val,c.val)∉(tableauShape T).cells:=by
    intro hc
    have hr:=youngCell_row_lt_card (tableauShape T) _ hc
    have hc':=youngCell_col_lt_card (tableauShape T) _ hc
    rw [ts] at hr hc'
    exact h ⟨hr,hc'⟩
  simp only [al,diagramHookGrid,Zah,decide_eq_false hnot]
lemma AX {N m:ℕ} (t:Fin N)
    (Q R:YoungTableau t.val) (array:Fin N → Bits (qubits m))
    (j:Fin ((t.val+1)*(t.val+1))):
    (match nb (q:=qubits m) t j with
      | none=> false
      | some a=> aY (qubits m) (ZaJ t.isLt) Q R array
          (bc N (qubits m) a))=
      al (diagramHookGrid (t.val+1) (tableauShape R)) j:=by
  obtain ⟨⟨r,c⟩,rfl⟩:=(finProdFinEquiv:Fin (t.val+1)×Fin (t.val+1) ≃ _).surjective j
  by_cases ht:0 < t.val
  · by_cases hr:r.val < t.val ∧ c.val < t.val
    · simp only [nb,dif_pos ht,Zah,dif_pos hr]
      rw [bu]
      simp only [a_]
      rw [dif_pos (by omega:t.val-1 < t.val)]
      rw [IT R _ _ (by omega)]
      simp only [al,diagramHookGrid,Zah]
    · simp only [nb,dif_pos ht,Zah,dif_neg hr]
      exact (B4 R r c hr).symm
  · simp only [nb,dif_neg ht]
    exact (B4 R r c (by omega)).symm
end
section
open QAlgorithms.Papers.Independent.Renew46.P26
lemma fourierStageWord_unselectedQ {N m:ℕ} (t:Fin N)
    (Q Q' R:YoungTableau t.val) (array:Fin N → Bits (qubits m))
    (u:aS (aV (m:=m) t)):
    aY (qubits m) (ZaJ t.isLt) Q R array u.val=
      aY (qubits m) (ZaJ t.isLt) Q' R array u.val:=by
  obtain ⟨j,hj⟩:=(bc N (qubits m)).surjective u.val
  have hu:∀ k,aV (m:=m) t k≠bc N (qubits m) j:=by
    rw [hj]
    exact u.property
  rw [← hj,bu,bu]
  rcases j with ⟨i,j⟩|(⟨i,j⟩|(⟨i,j⟩|(⟨i,j⟩|(⟨i,j⟩|⟨i,j⟩))))
  all_goals try rfl
  have ht:=zT t i j hu
  have hnot:¬i.val < t.val:=by omega
  simp only [a_,dif_neg hnot]
lemma W5 {N m:ℕ} (t:Fin N) (Q R:YoungTableau t.val)
    (array:Fin N → Bits (qubits m)) (u:aS (aV (m:=m) t)):
    aY (qubits m) (ZaJ t.isLt) Q R array u.val=iX t R array u:=
  fourierStageWord_unselectedQ t Q R R array u
end
section
open QAlgorithms.Papers.Independent.Renew46.P26
lemma fourierShapeCopyPermutation_unchanged {N q:ℕ} (t:Fin N)
    (x:Bits (ao N q)) (j:tF N q)
    (h:gO (q:=q) t j=none):
    bK (q:=q) t x (bc N q j)=x (bc N q j):=by
  rw [yr,h]
lemma H6 {N q:ℕ} (t i:Fin N)
    (x:Bits (ao N q)) (j:Fin q):
    bK (q:=q) t x (g7 N q i j)=x (g7 N q i j):=
  fourierShapeCopyPermutation_unchanged t x (.inl (i,j)) rfl
lemma Ei {N q:ℕ} (t i:Fin N)
    (x:Bits (ao N q)) (j:Fin (ay (i.val+1))):
    bK (q:=q) t x (nH N q i j)=x (nH N q i j):=
  fourierShapeCopyPermutation_unchanged t x (.inr (.inr (.inr (.inr (.inr ⟨i,j⟩))))) rfl
lemma y2 {N q:ℕ} (t i:Fin N)
    (x:Bits (ao N q)) (j:Fin (q+q)):
    bK (q:=q) t x (gM N q i j)=x (gM N q i j):=
  fourierShapeCopyPermutation_unchanged t x (.inr (.inl (i,j))) rfl
lemma zA {N q:ℕ} (t i:Fin N)
    (x:Bits (ao N q)) (j:Fin 2):
    bK (q:=q) t x (k4 N q i j)=x (k4 N q i j):=
  fourierShapeCopyPermutation_unchanged t x (.inr (.inr (.inl (i,j)))) rfl
lemma BI {N m:ℕ} (t:Fin N)
    (Q R:YoungTableau t.val) (array:Fin N → Bits (qubits m)) (j:Fin ((t.val+1)*(t.val+1))):
    bK (q:=qubits m) t
      (aY (qubits m) (ZaJ t.isLt) Q R array)
      (lC N (qubits m) t j)=
      al (diagramHookGrid (t.val+1) (tableauShape R)) j:=by
  rw [lC,yr]
  simp only [gO,if_pos rfl,if_true]
  have hz:aY (qubits m) (ZaJ t.isLt) Q R array
      (bc N (qubits m) (.inr (.inr (.inr (.inl ⟨t,j⟩)))))=false:=by
    rw [bu]
    simp only [a_,lt_self_iff_false,dif_neg (id:¬False)]
  rw [hz]
  have h:=AX t Q R array j
  cases hc:nb (q:=qubits m) t j <;> simp only [hc] at h ⊢
  · exact h
  · simpa only [ZbO] using h
lemma C2 {N m:ℕ} (t:Fin N)
    (Q R:YoungTableau t.val) (array:Fin N → Bits (qubits m)) (j:Fin ((t.val+1)*(t.val+1))):
    bK (q:=qubits m) t
      (aY (qubits m) (ZaJ t.isLt) Q R array)
      (mX N (qubits m) t j)=
      al (diagramHookGrid (t.val+1) (tableauShape R)) j:=by
  rw [mX,yr]
  simp only [gO,if_pos rfl,if_true]
  have hz:aY (qubits m) (ZaJ t.isLt) Q R array
      (bc N (qubits m) (.inr (.inr (.inr (.inr (.inl ⟨t,j⟩))))))=false:=by
    rw [bu]
    simp only [a_,lt_self_iff_false,dif_neg (id:¬False)]
  rw [hz]
  have h:=AX t Q R array j
  cases hc:nb (q:=qubits m) t j <;> simp only [hc] at h ⊢
  · exact h
  · simpa only [ZbO] using h
lemma Dn {N m:ℕ} (t:Fin N)
    (x:Bits (ao N (qubits m))) (u:aS (aV (m:=m) t)):
    bK (q:=qubits m) t x u.val=x u.val:=by
  obtain ⟨j,hj⟩:=(bc N (qubits m)).surjective u.val
  have hu:∀ k,aV (m:=m) t k≠bc N (qubits m) j:=by
    rw [hj]
    exact u.property
  rw [← hj]
  apply fourierShapeCopyPermutation_unchanged
  rcases j with ⟨i,j⟩|(⟨i,j⟩|(⟨i,j⟩|(⟨i,j⟩|(⟨i,j⟩|⟨i,j⟩))))
  all_goals try rfl
  · exact if_neg (y3 t i j hu)
  · exact if_neg (zB t i j hu)
end
section
open Matrix
open scoped Matrix ComplexConjugate
lemma xq {N q:ℕ} (t:Fin N):
    ∃ C:Circuit (ao N q) (ao N q),
      circuitSize C ≤ ao N q+15*min q (ay (t.val+1)) ∧
      (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*
        (ah (a7 (q:=q) t):Op (Bits (ao N q))) ∧
      (∀ x i,a7 (q:=q) t x (h9 t i)=x (ff t i)) ∧
      (∀ x i,a7 (q:=q) t x (ff t i)=x (h9 t i)) ∧
      (∀ x k,(∀ i,h9 t i≠k) → (∀ i,ff t i≠k) →
        a7 (q:=q) t x k=x k):=
  (exists_cleanDisjointSwapCircuit (h9 (q:=q) t) (ff t)
    (fourierMoveWire_disjoint t)).choose_spec
lemma Ib {N q:ℕ} (t:Fin N)
    (x:Bits (ao N q)) (i:Fin (min q (ay (t.val+1)))):
    a7 (q:=q) t x (h9 t i)=x (ff t i):=by
  obtain ⟨C,hs,ho,hc,ha,_,_⟩:=xq (q:=q) t
  exact ha x i
lemma Ek {N q:ℕ} (t:Fin N)
    (x:Bits (ao N q)) (i:Fin (min q (ay (t.val+1)))):
    a7 (q:=q) t x (ff t i)=x (h9 t i):=by
  obtain ⟨C,hs,ho,hc,_,ha,_⟩:=xq (q:=q) t
  exact ha x i
lemma xo {N q:ℕ} (t:Fin N)
    (x:Bits (ao N q)) (k:Fin (ao N q))
    (hu:∀ i,h9 t i≠k) (hv:∀ i,ff t i≠k):
    a7 (q:=q) t x k=x k:=by
  obtain ⟨C,hs,ho,hc,_,_,ha⟩:=xq (q:=q) t
  exact ha x k hu hv
end
section
open Matrix
open scoped Matrix ComplexConjugate
lemma As {N q:ℕ} (t:Fin N) (x:Bits (ao N q)):
    fI (q:=q) t x=
      a7 (q:=q) t (bK (q:=q) t x):=rfl
end
section
set_option maxHeartbeats 800000
open Matrix
open scoped Matrix ComplexConjugate
end
section
set_option maxHeartbeats 800000
open Matrix
open scoped Matrix ComplexConjugate ENNReal
end
section
lemma I6 (N m:ℕ) (hq:N < 2^qubits m) (n:ℕ) (hn:n+1 ≤ N):
    cT N m hq (n+1) hn=
      ic (⟨n,by omega⟩:Fin N) hq*cT N m hq n (by omega):=rfl
lemma FK (N m:ℕ) (hq:N < 2^qubits m) (n:ℕ) (hn:n ≤ N):
    cT N m hq n hn=
      (ZbF (fun t:Fin n=> ic (Zaz hn t) hq)).reverse.prod:=by
  induction n with
  | zero=> simp only [cT,Zfz,List.reverse_nil,ZbN]
  | succ n ih=>
    rw [I6,ZfA,ZfB,List.reverse_append,Zdm]
    simp only [List.reverse_cons,List.reverse_nil,List.nil_append,ZeF]
    rw [ih (by omega)]
    rfl
lemma I7 (N m:ℕ) (hq:N < 2^qubits m):
    cT N m hq N le_rfl=
      ((ZeA N).reverse.map (fun t=> ic t hq)).prod:=by
  rw [FK,List.ofFn_eq_map,← List.map_reverse]
  rfl
end
section
open BooleanPrograms
lemma fourierArray_candidate_disjoint {N q:ℕ} (t:Fin N) (i:Fin q)
    (j:Fin (ay (t.val+1))):
    cx t i≠cE (q:=q) t j:=by
  intro he
  change bc N q (.inl (t,i))=
    bc N q (.inr (.inr (.inr (.inr (.inr ⟨t,j⟩))))) at he
  exact Sum.inl_ne_inr ((bc N q).injective he)
lemma Wr {N q:ℕ} (t:Fin N) (j:Fin q)
    (hj:min q (ay (t.val+1)) ≤ j.val):
    ∀ i,h9 (q:=q) t i≠cx t j:=by
  intro i he
  change cx t (Zaz (Zel _ _) i)=cx t j at he
  have hv:=congrArg ZaV ((cx t).injective he)
  simp only [Zdb] at hv
  have hi:=i.isLt
  omega
lemma RX {N q:ℕ} (t:Fin N)
    (j:Fin (ay (t.val+1)))
    (hj:min q (ay (t.val+1)) ≤ j.val):
    ∀ i,ff (q:=q) t i≠cE t j:=by
  intro i he
  change cE t (Zaz (ZfE _ _) i)=cE t j at he
  have hv:=congrArg ZaV ((cE (q:=q) t).injective he)
  simp only [Zdb] at hv
  have hi:=i.isLt
  omega
lemma MG {N q:ℕ} (t:Fin N) (x:Bits (ao N q)) (v:ℕ)
    (hv:v < 2^ay (t.val+1))
    (ha:∀ j,x (cx t j)=au q v j)
    (hc:∀ j,x (cE (q:=q) t j)=false) (j:Fin q):
    a7 (q:=q) t x (cx t j)=false:=by
  by_cases hj:j.val < min q (ay (t.val+1))
  · let i:Fin (min q (ay (t.val+1))):=⟨j.val,hj⟩
    have hu:h9 (q:=q) t i=cx t j:=
      congrArg (cx t) (Zak rfl)
    rw [← hu,Ib]
    exact hc _
  · have hj':min q (ay (t.val+1)) ≤ j.val:=by omega
    have hclear:=xo (q:=q) t x (cx t j)
      (Wr t j hj') (fun i=> Zbg (fourierArray_candidate_disjoint t j _))
    rw [hclear,ha]
    change Zay v j.val=false
    exact Zer (hv.trans_le
      (Zbo (by decide) (by omega)))
lemma Ja {N q:ℕ} (t:Fin N) (x:Bits (ao N q)) (v:ℕ)
    (hv:v < 2^q) (ha:∀ j,x (cx t j)=au q v j)
    (hc:∀ j,x (cE (q:=q) t j)=false)
    (j:Fin (ay (t.val+1))):
    a7 (q:=q) t x (cE t j)=au (ay (t.val+1)) v j:=by
  by_cases hj:j.val < min q (ay (t.val+1))
  · let i:Fin (min q (ay (t.val+1))):=⟨j.val,hj⟩
    have hu:ff (q:=q) t i=cE t j:=
      congrArg (cE (q:=q) t) (Zak rfl)
    rw [← hu,Ek]
    change x (cx t (Zaz (Zel _ _) i))=_
    rw [ha]
    rfl
  · have hj':min q (ay (t.val+1)) ≤ j.val:=by omega
    have hclear:=xo (q:=q) t x (cE t j)
      (fun i=> fourierArray_candidate_disjoint t _ j) (RX t j hj')
    rw [hclear,hc]
    symm
    exact Zer (hv.trans_le
      (Zbo (by decide) (by omega)))
end
section
open QAlgorithms.Papers.Independent.Renew46.P26
lemma MC {N m:ℕ} (t:Fin N)
    (i:Fin (min (qubits m) (ay (t.val+1)))):
    ∃ j,aV (m:=m) t j=ff (q:=qubits m) t i:=
  ⟨_,FN t (Zaz (ZfE _ _) i)⟩
lemma Ia {N m:ℕ} (t:Fin N)
    (x:Bits (ao N (qubits m))) (u:aS (aV (m:=m) t))
    (ha:∀ j,cx t j≠u.val):
    a7 (q:=qubits m) t x u.val=x u.val:=by
  apply xo
  · intro i
    exact ha (Zaz (Zel _ _) i)
  · intro i hi
    obtain ⟨j,hj⟩:=MC (m:=m) t i
    exact u.property j (hj.trans hi)
lemma E_ {N m:ℕ} (t:Fin N) (R:YoungTableau t.val)
    (a:Fin N → Bits (qubits m)) (v:Bits (qubits m))
    (u:aS (aV (m:=m) t))
    (ha:∀ j,cx t j≠u.val):
    iX t R (Zag a t v) u=iX t R a u:=by
  obtain ⟨j,hj⟩:=(bc N (qubits m)).surjective u.val
  change aY (qubits m) (ZaJ t.isLt) R R (Zag a t v) u.val=
    aY (qubits m) (ZaJ t.isLt) R R a u.val
  rw [← hj,bu,bu]
  rcases j with ⟨i,j⟩|(⟨i,j⟩|(⟨i,j⟩|(⟨i,j⟩|(⟨i,j⟩|⟨i,j⟩))))
  all_goals try rfl
  have hit:i≠t:=by
    intro he
    subst i
    exact ha j hj
  change (Zag a t v i) j=a i j
  rw [Zax hit]
end
section
open QAlgorithms.Papers.Independent.Renew46.P26 BooleanPrograms
lemma Ga {N m:ℕ} (t:Fin N) (Q R:YoungTableau t.val)
    (a:Fin N → Bits (qubits m)) (j:Fin (qubits m)):
    bK (q:=qubits m) t
      (aY (qubits m) (ZaJ t.isLt) Q R a) (cx t j)=a t j:=by
  change bK (q:=qubits m) t _ (g7 N (qubits m) t j)=_
  rw [H6,gH]
lemma BZ {N m:ℕ} (t:Fin N) (Q R:YoungTableau t.val)
    (a:Fin N → Bits (qubits m)) (j:Fin (ay (t.val+1))):
    bK (q:=qubits m) t
      (aY (qubits m) (ZaJ t.isLt) Q R a) (cE t j)=false:=by
  change bK (q:=qubits m) t _ (nH N (qubits m) t j)=_
  rw [Ei,nH,bu]
  rfl
lemma I8 {N m:ℕ} (t:Fin N) (Q R:YoungTableau t.val)
    (a:Fin N → Bits (qubits m)) (v:Fin (t.val+1))
    (ha:a t=au (qubits m) v.val)
    (u:aS (aV (m:=m) t)):
    fI (q:=qubits m) t
      (aY (qubits m) (ZaJ t.isLt) Q R a) u.val=
      iX t R (Zag a t (fun _=> false)) u:=by
  let x:=aY (qubits m) (ZaJ t.isLt) Q R a
  let y:=bK (q:=qubits m) t x
  have aac:∀ j,y (cx t j)=au (qubits m) v.val j:=by
    intro j
    exact (Ga t Q R a j).trans (congrFun ha j)
  have abK:∀ j,y (cE t j)=false:=BZ t Q R a
  rw [As]
  by_cases hmem:∃ j,cx t j=u.val
  · obtain ⟨j,hj⟩:=hmem
    change a7 (q:=qubits m) t y u.val=
      aY (qubits m) (ZaJ t.isLt) R R (Zag a t (fun _=> false)) u.val
    rw [← hj]
    have hclear:=MG t y v.val
      (v.isLt.trans (lT (t.val+1) (by omega))) aac abK j
    rw [hclear]
    change false=aY (qubits m) (ZaJ t.isLt) R R
      (Zag a t (fun _=> false)) (g7 N (qubits m) t j)
    rw [gH,ZaK]
  · have hnot:∀ j,cx t j≠u.val:=by simpa only [not_exists] using hmem
    rw [Ia t y u hnot]
    change bK (q:=qubits m) t x u.val=_
    rw [Dn]
    exact (W5 t Q R a u).trans (E_ t R a _ u hnot).symm
end
section
lemma xX {N q:ℕ} (t:Fin N) (x:Bits (ao N q))
    (j:tF N q)
    (ha:∀ i:Fin q,j≠.inl (t,i))
    (hc:∀ i:Fin (ay (t.val+1)),j≠.inr (.inr (.inr (.inr (.inr ⟨t,i⟩))))):
    a7 (q:=q) t x (bc N q j)=x (bc N q j):=by
  apply xo
  · intro i hi
    apply ha (Zaz (Zel _ _) i)
    have he:bc N q (.inl (t,Zaz (Zel _ _) i))=bc N q j:=hi
    exact ((bc N q).injective he).symm
  · intro i hi
    apply hc (Zaz (ZfE _ _) i)
    have he:bc N q (.inr (.inr (.inr (.inr (.inr ⟨t,Zaz (ZfE _ _) i⟩)))))=
        bc N q j:=hi
    exact ((bc N q).injective he).symm
lemma Gb {N q:ℕ} (t i:Fin N) (x:Bits (ao N q)) (j:Fin (q+q)):
    a7 (q:=q) t x (gM N q i j)=x (gM N q i j):=by
  exact xX t x (.inr (.inl (i,j)))
    (by intro k h;cases h) (by intro k h;cases h)
lemma JE {N q:ℕ} (t i:Fin N) (x:Bits (ao N q)) (j:Fin 2):
    a7 (q:=q) t x (k4 N q i j)=x (k4 N q i j):=by
  exact xX t x (.inr (.inr (.inl (i,j))))
    (by intro k h;cases h) (by intro k h;cases h)
lemma Tq {N q:ℕ} (t i:Fin N) (x:Bits (ao N q)) (j:Fin ((i.val+1)*(i.val+1))):
    a7 (q:=q) t x (lC N q i j)=x (lC N q i j):=by
  exact xX t x (.inr (.inr (.inr (.inl ⟨i,j⟩))))
    (by intro k h;cases h) (by intro k h;cases h)
lemma Vd {N q:ℕ} (t i:Fin N) (x:Bits (ao N q)) (j:Fin ((i.val+1)*(i.val+1))):
    a7 (q:=q) t x (mX N q i j)=x (mX N q i j):=by
  exact xX t x (.inr (.inr (.inr (.inr (.inl ⟨i,j⟩)))))
    (by intro k h;cases h) (by intro k h;cases h)
end
section
set_option maxHeartbeats 600000
open QAlgorithms.Papers.Independent.Renew46.P26 BooleanPrograms
lemma Lu {N m:ℕ} (t:Fin N) (Q R:YoungTableau t.val)
    (a:Fin N → Bits (qubits m)) (v:Fin (t.val+1))
    (hq:t.val+1 ≤ 2^qubits m) (ha:a t=au (qubits m) v.val):
    (fun j=> fI (q:=qubits m) t
      (aY (qubits m) (ZaJ t.isLt) Q R a) (aV (m:=m) t j))=
      ft t.val m false false (bb (qubits m) Q)
        (al (diagramHookGrid (t.val+1) (tableauShape R)))
        (al (diagramHookGrid (t.val+1) (tableauShape R)))
        (au (ay (t.val+1)) v.val) (fun _=> false):=by
  let x:=aY (qubits m) (ZaJ t.isLt) Q R a
  let y:=bK (q:=qubits m) t x
  have aac:∀ j,y (cx t j)=au (qubits m) v.val j:=by
    intro j
    exact (Ga t Q R a j).trans (congrFun ha j)
  have abK:∀ j,y (cE t j)=false:=BZ t Q R a
  funext j
  obtain ⟨b,rfl⟩:=(kD t.val m).surjective j
  rw [As,wK,lY]
  rcases b with b|(b|(b|((b|b)|(b|b))))
  all_goals dsimp only [jH]
  · change a7 (q:=qubits m) t y (k4 N (qubits m) t 0)=false
    rw [JE]
    dsimp only [y,x]
    rw [zA,k4,bu]
    simp only [a_,lt_self_iff_false,decide_false]
  · obtain ⟨⟨i,b⟩,rfl⟩:=(finProdFinEquiv:Fin t.val×Fin (qubits m+qubits m) ≃ _).surjective b
    simp only [gS,Zah]
    change a7 (q:=qubits m) t y
      (gM N (qubits m) (Zaz (ZaJ t.isLt) i) b)=bb (qubits m) Q (finProdFinEquiv (i,b))
    rw [Gb]
    dsimp only [y,x]
    rw [y2,fourierStageWord_tableau,gT]
  · change a7 (q:=qubits m) t y (k4 N (qubits m) t 1)=false
    rw [JE]
    dsimp only [y,x]
    rw [zA,k4,bu]
    simp only [a_,lt_self_iff_false,decide_false]
  · change a7 (q:=qubits m) t y (lC N (qubits m) t b)=_
    rw [Tq]
    exact BI t Q R a b
  · change a7 (q:=qubits m) t y (cE t b)=_
    exact Ja t y v.val (v.isLt.trans_le hq) aac abK b
  · change a7 (q:=qubits m) t y (mX N (qubits m) t b)=_
    rw [Vd]
    exact C2 t Q R a b
  · change a7 (q:=qubits m) t y (gM N (qubits m) t b)=false
    rw [Gb]
    dsimp only [y,x]
    rw [y2,gM,bu]
    simp only [a_,lt_self_iff_false,dif_neg (id:¬False)]
end
section
open QAlgorithms.Papers.Independent.Renew46.P26 BooleanPrograms
lemma fourierPrepare_stage_eq_frame {N m:ℕ} (t:Fin N) (lam:Shape t.val)
    (P:Fin (spechtDim lam)) (R:YoungTableau t.val) (a:Fin N → Bits (qubits m))
    (v:Fin (t.val+1)) (hq:t.val+1 ≤ 2^qubits m)
    (ha:a t=au (qubits m) v.val) (hR:tableauShape R=lam.val):
    fI (q:=qubits m) t
      (aY (qubits m) (ZaJ t.isLt)
        (dc lam.property.1 ((aK lam).symm P).val) R a)=
      nv t (by omega) R (Zag a t (fun _=> false)) (v,⟨lam,P⟩):=by
  let Q:=dc lam.property.1 ((aK lam).symm P).val
  apply (aU (aV (m:=m) t)).injective
  have hr:aU (aV (m:=m) t)
      (nv t (by omega) R (Zag a t (fun _=> false)) (v,⟨lam,P⟩))=
      (fM m (by omega) lam (v,P),iX t R (Zag a t (fun _=> false))):=
    aR _ _ _
  rw [hr]
  apply ZaA
  · change (fun j=> fI (q:=qubits m) t
      (aY (qubits m) (ZaJ t.isLt) Q R a)
      (aV t j))=fM m (by omega) lam (v,P)
    rw [Lu t Q R a v hq ha,kE,hR]
    rfl
  · funext u
    exact I8 t Q R a v ha u
end
section
open QAlgorithms.Papers.Independent.Renew46.P26
lemma Dm {N m:ℕ} (t:Fin N)
    (Q R:YoungTableau t.val) (Q' R':YoungTableau (t.val+1))
    (array:Fin N → Bits (qubits m))
    (hR:∀ k (hk:k ≤ t.val),aQ R' k (by omega)=aQ R k hk)
    (u:aS (aV (m:=m) t)):
    aY (qubits m) (Zbk t.isLt) Q' R' array u.val=
      aY (qubits m) (ZaJ t.isLt) Q R array u.val:=by
  obtain ⟨j,hj⟩:=(bc N (qubits m)).surjective u.val
  have hu:∀ k,aV (m:=m) t k≠bc N (qubits m) j:=by
    rw [hj]
    exact u.property
  rw [← hj,bu,bu]
  rcases j with ⟨i,j⟩|(⟨i,j⟩|(⟨i,j⟩|(⟨i,j⟩|(⟨i,j⟩|⟨i,j⟩))))
  · rfl
  · have ht:=zT t i j hu
    have hnot:¬i.val < t.val+1:=by omega
    have ac1:¬i.val < t.val:=by omega
    simp only [a_,dif_neg hnot,dif_neg ac1]
  · have hne:=I9 t i j hu
    have hv:i.val≠t.val:=fun h=> hne (Zak h)
    have he:(i.val < t.val+1) ↔ (i.val < t.val):=by omega
    simp only [a_,he]
  · have hne:=y3 t i j hu
    have hv:i.val≠t.val:=fun h=> hne (Zak h)
    by_cases hi:i.val < t.val
    · have hi':i.val < t.val+1:=by omega
      simp only [a_,dif_pos hi',dif_pos hi]
      exact congrArg (fun T=> al (diagramHookGrid (i.val+1) (tableauShape T)) j)
        (hR i.val (by omega))
    · have hi':¬i.val < t.val+1:=by omega
      simp only [a_,dif_neg hi',dif_neg hi]
  · have hne:=zB t i j hu
    have hv:i.val≠t.val:=fun h=> hne (Zak h)
    by_cases hi:i.val < t.val
    · have hi':i.val < t.val+1:=by omega
      simp only [a_,dif_pos hi',dif_pos hi]
      exact congrArg (fun T=> al (diagramHookGrid (i.val+1) (tableauShape T)) j)
        (hR (i.val+1) (by omega))
    · have hi':¬i.val < t.val+1:=by omega
      simp only [a_,dif_neg hi',dif_neg hi]
  · rfl
end
section
open QAlgorithms.Papers.Independent.Renew46.P26
lemma RW {n q:ℕ} (T:YoungTableau (n+1)) (i:Fin n) (j:Fin (q+q)):
    (rX n q (bb q T)).1 (finProdFinEquiv (i,j))=
      eh q (T.val i.castSucc) j:=by
  change bb q T (ZaI (by ring:n*(q+q)+(q+q)=(n+1)*(q+q))
      ((finProdFinEquiv (i,j)).castAdd (q+q)))=_
  have he:ZaI (by ring:n*(q+q)+(q+q)=(n+1)*(q+q))
      ((finProdFinEquiv (i,j)).castAdd (q+q))=finProdFinEquiv (i.castSucc,j):=by
    apply Zak
    simp only [ZdL,Zei,finProdFinEquiv_apply_val,Zeq]
  rw [he,gT]
lemma Qw {n q:ℕ} (T:YoungTableau (n+1)) (j:Fin (q+q)):
    (rX n q (bb q T)).2 j=eh q (T.val (Zal n)) j:=by
  change bb q T (ZaI (by ring:n*(q+q)+(q+q)=(n+1)*(q+q))
      (j.natAdd (n*(q+q))))=_
  have he:ZaI (by ring:n*(q+q)+(q+q)=(n+1)*(q+q))
      (j.natAdd (n*(q+q)))=finProdFinEquiv (Zal n,j):=by
    apply Zak
    simp only [ZdL,Zdr,finProdFinEquiv_apply_val,Zdx]
    ring
  rw [he,gT]
end
section
open QAlgorithms.Papers.Independent.Renew46.P26
lemma H5 {N m:ℕ} (t:Fin N)
    (Q R:YoungTableau (t.val+1)) (array:Fin N → Bits (qubits m)):
    (fun j=> aY (qubits m) (Zbk t.isLt) Q R array
      (aV (m:=m) t j))=
      ft t.val m true true
        (rX t.val (qubits m) (bb (qubits m) Q)).1
        (al (diagramHookGrid (t.val+1)
          (tableauShape (aQ R t.val (by omega)))))
        (al (diagramHookGrid (t.val+1) (tableauShape R))) (fun _=> false)
        (rX t.val (qubits m) (bb (qubits m) Q)).2:=by
  funext j
  obtain ⟨a,rfl⟩:=(kD t.val m).surjective j
  rw [wK,bu,lY]
  rcases a with a|(a|(a|((a|a)|(a|a))))
  · simp only [gS,a_,jH,
      decide_true,Zda]
  · obtain ⟨⟨i,b⟩,rfl⟩:=(finProdFinEquiv:Fin t.val×Fin (qubits m+qubits m) ≃ _).surjective a
    simp only [gS,Zah,a_,Zdb,
      jH]
    rw [dif_pos (by omega:i.val < t.val+1),RW]
    rfl
  · simp only [gS,a_,jH,
      decide_true,Zda]
  · simp only [gS,a_,jH,
      dif_pos (Zda t.val)]
  · rfl
  · simp only [gS,a_,jH,
      dif_pos (Zda t.val),xe]
  · simp only [gS,a_,jH,
      dif_pos (Zda t.val)]
    rw [Qw]
    rfl
end
section
open QAlgorithms.Papers.Independent.Renew46.P26
lemma FL {N m:ℕ} (t:Fin N) (hm:t.val+1 ≤ m)
    (lam:Shape t.val) (z:ed lam)
    (R:YoungTableau t.val) (R':YoungTableau (t.val+1))
    (array:Fin N → Bits (qubits m)) (abQ:tableauShape R=lam.val)
    (aa8:tableauShape R'=z.1.val.val)
    (hR:∀ k (hk:k ≤ t.val),aQ R' k (by omega)=aQ R k hk):
    pT t hm R array ⟨lam,z⟩=
      aY (qubits m) (Zbk t.isLt)
        (dc z.1.val.property.1 ((aK z.1.val).symm z.2).val) R' array:=by
  let Q:=dc z.1.val.property.1 ((aK z.1.val).symm z.2).val
  apply (aU (aV (m:=m) t)).injective
  have he:aU (aV (m:=m) t)
      (pT t hm R array ⟨lam,z⟩)=
      (kt m hm lam z,iX t R array):=
    aR _ _ _
  rw [he]
  apply ZaA
  · change kt m hm lam z=(fun j=>
      aY (qubits m) (Zbk t.isLt) Q R' array (aV t j))
    rw [H5]
    have hp:tableauShape (aQ R' t.val (by omega))=lam.val:=by
      rw [hR t.val le_rfl,xe,abQ]
    rw [hp,aa8,inductionOutputFrame_eq_pack]
  · funext u
    exact (Dm t R R Q R' array hR u).symm
end
section
open Matrix
open scoped Matrix ComplexConjugate
lemma Pd {n m:ℕ} (hm:n+1 ≤ m) (hq:n+1 < 2^qubits m) (lam:Shape n):
    (dF n m (by omega):Op (Bits (aq n m)))*
      aa (fM m (by omega) lam)=os m hm lam:=by
  let U:Op (Bits (aq n m)):=dF n m (by omega)
  let E:=aa (jv m (by omega:n ≤ 2^qubits m))
  let J:=aa (nF lam)
  have he:E*J=aa (fM m (by omega) lam):=
    inclusion_mul_inclusion (jv m (by omega)) (nF lam)
  calc
    _=U*(E*J):=congrArg (fun M:Matrix (Bits (aq n m))
      (Fin (n+1)×Fin (spechtDim lam)) ℂ=> U*M) he.symm
    _=(U*E)*J:=(Zad U E J).symm
    _=g5 m hm*J:=congrArg (fun M=> M*J)
      (CN n m hm hq)
    _=_:=AU m hm lam
lemma N7 {N m:ℕ} (t:Fin N) (hm:N ≤ m) (hq:N < 2^qubits m)
    (R:QAlgorithms.Papers.Independent.Renew46.P26.YoungTableau t.val)
    (array:Fin N → Bits (qubits m)) (lam:Shape t.val) (i:Fin (t.val+1)) (P:Fin (spechtDim lam)):
    (iv t hq:Op (Bits (ao N (qubits m))))*ᵥ
      ak (nv t (by omega) R array (i,⟨lam,P⟩))=
      ∑ z:ed lam,b1 lam z (i,P) •
        ak (pT t (by omega) R array ⟨lam,z⟩):=by
  let e:=aV (m:=m) t
  let env:=iX t R array
  let U:=dF t.val m (by omega)
  have ha:(U:Op (Bits (aq t.val m)))*ᵥ
      ak (fM m (by omega) lam (i,P))=
      ∑ z:ed lam,b1 lam z (i,P) •
        ak (kt m (by omega) lam z):=by
    have hh:=congrArg (fun M=> M*ᵥbasisColumn (i,P))
      (Pd (by omega:t.val+1 ≤ m) (by omega) lam)
    rw [← Zap,inclusionMatrix_mulVec_basisColumn] at hh
    exact hh.trans (yj (kt m (by omega) lam)
      (b1 lam) (i,P))
  exact w6 e env (U:Op (Bits (aq t.val m))) _ _ _ ha
end
section
set_option maxHeartbeats 800000
open Matrix
open scoped Matrix ComplexConjugate
open BooleanPrograms
lemma Kp {N m:ℕ} (t:Fin N) (hm:N ≤ m) (hq:N < 2^qubits m)
    (lam:Shape t.val) (P R:Fin (spechtDim lam)) (a:Fin N → Bits (qubits m))
    (v:Fin (t.val+1)) (ha:a t=au (qubits m) v.val):
    (ic t hq:Op (Bits (ao N (qubits m))))*ᵥ
      ak (aY (qubits m) (ZaJ t.isLt)
        (bg lam P) (bg lam R) a)=
      ∑ z:ed lam,b1 lam z (v,P) •
        ak (aY (qubits m) (Zbk t.isLt)
          (bg z.1.val z.2)
          (bg z.1.val (bT lam z.1.val z.1.property R))
          (Zag a t (fun _=> false))):=by
  let a':=Zag a t (fun _=> false)
  let R0:=bg lam R
  let input:=aY (qubits m) (ZaJ t.isLt) (bg lam P) R0 a
  let prepared:=nv t (by omega:t.val ≤ 2^qubits m) R0 a' (v,⟨lam,P⟩)
  have hs:fI (q:=qubits m) t input=prepared:=
    fourierPrepare_stage_eq_frame t lam P R0 a v (by omega) ha (nO lam R)
  have hfirst:(ic t hq:Op (Bits (ao N (qubits m))))*ᵥbasisColumn input=
      (iv t hq:Op (Bits (ao N (qubits m))))*ᵥbasisColumn prepared:=by
    change ((iv t hq:Op (Bits (ao N (qubits m))))*
      (ah (fI (q:=qubits m) t):Op (Bits (ao N (qubits m)))))*ᵥ_=_
    rw [← Zap,de]
    exact congrArg (fun x:Bits (ao N (qubits m))=>
      (iv t hq:Op (Bits (ao N (qubits m))))*ᵥbasisColumn x) hs
  have hcol:=N7 t hm hq R0 a' lam v P
  refine hfirst.trans (hcol.trans ?_)
  apply Zaj rfl
  intro z _
  have hw:=FL t (by omega) lam z R0
    (bg z.1.val (bT lam z.1.val z.1.property R)) a'
    (nO lam R) (nO _ _)
    (fun k hk=> youngFiniteTableau_append_prefix lam z.1.val z.1.property R k hk)
  exact congrArg (fun x:Bits (ao N (qubits m))=>
    b1 lam z (v,P) • ak x) hw
end
section
set_option maxHeartbeats 600000
open Matrix
open scoped Matrix ComplexConjugate
lemma Ko (n d D:ℕ) (hd:0 < d):
    bE (G:=Fin ((n+1)*d)) D*
      bE (G:=Zae (Fin n)) d=
      bE (G:=Zae (Fin (n+1))) D:=by
  unfold bE
  simp only [Zan,Zea,← ZcZ]
  rw [← Real.sqrt_mul (by positivity:0 ≤ (D:ℝ)/(((n+1)*d:ℕ):ℝ))]
  congr 2
  rw [Zfn]
  simp only [Zdn,Zcw,Zcx]
  have hd':(d:ℝ)≠0:=Nat.cast_ne_zero.mpr (ZcG hd)
  field_simp
lemma Ou {n:ℕ} (lam:Shape n) (mu:jg n lam)
    (i:Fin (n+1)) (h:Zae (Fin n)) (Q:Fin (spechtDim mu.val)) (R:Fin (spechtDim lam)):
    (∑ P:Fin (spechtDim lam),b1 lam ⟨mu,Q⟩ (i,P)*
      b0 n ⟨lam,(P,R)⟩ h)=
      b0 (n+1) ⟨mu.val,(Q,bT lam mu.val mu.property R)⟩
        (mc n (i,h)):=by
  let J:=dn lam mu.val mu.property
  let A:Op (Fin (spechtDim mu.val)):=aX mu.val (cK i)
  let B:Op (Fin (spechtDim lam)):=aX lam h
  let T:Op (Fin (spechtDim mu.val)):=aX mu.val (f5 n h)
  have hJ:T*J=J*B:=youngFiniteBranch_intertwines lam mu.val mu.property h
  have hprod:(A*J)*B=(A*T)*J:=by
    rw [Zad,← hJ,← Zad]
  have Lr:∑ P:Fin (spechtDim lam),(A*J) Q P*B P R=
      (aX mu.val (mc n (i,h)):Op (Fin (spechtDim mu.val))) Q
        (bT lam mu.val mu.property R):=by
    change ((A*J)*B) Q R=_
    rw [hprod]
    have hAB:A*T=(aX mu.val (mc n (i,h)):Op (Fin (spechtDim mu.val))):=by
      exact congrArg (fun U:Zab (Fin (spechtDim mu.val)) ℂ=> (U:Op (Fin (spechtDim mu.val))))
        (map_mul (aX mu.val) (cK i) (f5 n h)).symm
    rw [hAB]
    dsimp only [J]
    rw [zn,wG]
    rfl
  change (∑ P:Fin (spechtDim lam),
    (bE (G:=Fin ((n+1)*spechtDim lam)) (spechtDim mu.val)*(A*J) Q P)*
      (bE (G:=Zae (Fin n)) (spechtDim lam)*B P R))=_
  have hs:(∑ P:Fin (spechtDim lam),
    (bE (G:=Fin ((n+1)*spechtDim lam)) (spechtDim mu.val)*(A*J) Q P)*
      (bE (G:=Zae (Fin n)) (spechtDim lam)*B P R))=
      (bE (G:=Fin ((n+1)*spechtDim lam)) (spechtDim mu.val)*
        bE (G:=Zae (Fin n)) (spechtDim lam))*
          (∑ P:Fin (spechtDim lam),(A*J) Q P*B P R):=by
    rw [ZaM]
    apply Zaj rfl
    intro P _
    ring
  rw [hs,Lr,Ko n _ _ (qA lam)]
  rfl
end
section
lemma sum_sigma_product {L V:Type} [Fintype L] [AddCommMonoid V]
    (A B:L → Type) [∀ l,Fintype (A l)] [∀ l,Fintype (B l)]
    (f:(l:L)×(A l×B l) → V):
    (∑ p,f p)=∑ l,∑ a,∑ b,f ⟨l,(a,b)⟩:=by
  simp only [Zcz,Zbx]
lemma sum_fourier_transition {L V:Type} [Fintype L] [AddCommMonoid V] [Module ℂ V]
    (P Z:L → Type) [∀ l,Fintype (P l)] [∀ l,Fintype (Z l)]
    (a:∀ l,P l → P l → ℂ) (b:∀ l,Z l → P l → ℂ) (f:∀ l,P l → Z l → V):
    (∑ l,∑ p,∑ r,a l p r • (∑ z,b l z p •f l r z))=
      ∑ l,∑ r,∑ z,(∑ p,b l z p*a l p r) •f l r z:=by
  simp only [ZcJ,smul_smul]
  apply Zaj rfl
  intro l _
  rw [ZbX]
  apply Zaj rfl
  intro r _
  rw [ZbX]
  apply Zaj rfl
  intro z _
  rw [Finset.sum_smul]
  apply Zaj rfl
  intro p _
  rw [mul_comm]
end
section
set_option maxHeartbeats 800000
lemma It {V:Type} [AddCommMonoid V] [Module ℂ V]
    (n:ℕ) (i:Fin (n+1)) (h:Zae (Fin n))
    (f:ds (@spechtDim (n+1)) → V):
    (∑ p:ds (@spechtDim n),b0 n p h •
      (∑ z:ed p.1,b1 p.1 z (i,p.2.1) •
        f ⟨z.1.val,(z.2,bT p.1 z.1.val z.1.property p.2.2)⟩))=
      ∑ q:ds (@spechtDim (n+1)),b0 (n+1) q (mc n (i,h)) •f q:=by
  let aaF:ds (@spechtDim n) → V:=fun p=> b0 n p h •
    (∑ z:ed p.1,b1 p.1 z (i,p.2.1) •
      f ⟨z.1.val,(z.2,bT p.1 z.1.val z.1.property p.2.2)⟩)
  let newTerm:ds (@spechtDim (n+1)) → V:=fun q=>
    b0 (n+1) q (mc n (i,h)) •f q
  calc
    _=∑ lam:Shape n,∑ P:Fin (spechtDim lam),∑ R:Fin (spechtDim lam),aaF ⟨lam,(P,R)⟩:=
      sum_sigma_product (fun lam:Shape n=> Fin (spechtDim lam)) (fun lam=> Fin (spechtDim lam)) aaF
    _=∑ lam:Shape n,∑ R:Fin (spechtDim lam),∑ z:ed lam,
        (∑ P:Fin (spechtDim lam),b1 lam z (i,P)*
          b0 n ⟨lam,(P,R)⟩ h) •
            f ⟨z.1.val,(z.2,bT lam z.1.val z.1.property R)⟩:=
      sum_fourier_transition (fun lam:Shape n=> Fin (spechtDim lam)) ed
        (fun lam P R=> b0 n ⟨lam,(P,R)⟩ h)
        (fun lam z P=> b1 lam z (i,P))
        (fun lam R z=> f ⟨z.1.val,(z.2,bT lam z.1.val z.1.property R)⟩)
    _=∑ lam:Shape n,∑ R:Fin (spechtDim lam),∑ z:ed lam,
        newTerm (og n ⟨lam,(R,z)⟩):=by
      apply Zaj rfl
      intro lam _
      apply Zaj rfl
      intro R _
      apply Zaj rfl
      intro z _
      exact congrArg (fun c:ℂ=> c • f
        ⟨z.1.val,(z.2,bT lam z.1.val z.1.property R)⟩)
        (Ou lam z.1 i h z.2 R)
    _=∑ p:YoungFourierBranchIndex n,newTerm (og n p):=
      (sum_sigma_product (fun lam:Shape n=> Fin (spechtDim lam)) ed
        (fun p=> newTerm (og n p))).symm
    _=_:=(og n).sum_comp newTerm
end
section
set_option maxHeartbeats 1600000
open Matrix
open scoped Matrix ComplexConjugate
open BooleanPrograms
lemma N6 {N m:ℕ} (hm:N ≤ m) (hq:N < 2^qubits m)
    (n:ℕ) (hn:n ≤ N) (g:Zae (Fin n)) (tail:Fin N → Bits (qubits m)):
    (cT N m hq n hn:Op (Bits (ao N (qubits m))))*ᵥ
      ak (aY (qubits m) (ZaE N) emptyYoungTableau emptyYoungTableau
        (f6 (qubits m) n hn g tail))=
      ∑ p:ds (@spechtDim n),b0 n p g •
        ak (gf m hn (f1 (qubits m) n tail) p):=by
  induction n generalizing tail with
  | zero=>
    letI:=fourierIndex_zero_unique
    simp only [I5,Zgh,ZbW,
      lehmerPrefixArray_zero,Ww,Zfy,LP,
      one_smul,gf,Sp]
  | succ n ih=>
    let t:Fin N:=⟨n,by omega⟩
    let v:=((bY n).symm g).1
    let h:=((bY n).symm g).2
    let tail':=Zag tail t (au (qubits m) v.val)
    let a:=f1 (qubits m) n tail'
    let a':=f1 (qubits m) (n+1) tail
    let U:Op (Bits (ao N (qubits m))):=ic t hq
    let seed:=fun b:Fin N → Bits (qubits m)=>
      ak (aY (qubits m) (ZaE N) emptyYoungTableau emptyYoungTableau b)
    have aac:f6 (qubits m) (n+1) hn g tail=
        f6 (qubits m) n (by omega) h tail':=
      lehmerPrefixArray_succ (qubits m) n hn g tail
    have hfirst:(cT N m hq (n+1) hn:Op (Bits (ao N (qubits m))))*ᵥ
        seed (f6 (qubits m) (n+1) hn g tail)=
        U*ᵥ((cT N m hq n (by omega):Op (Bits (ao N (qubits m))))*ᵥ
          seed (f6 (qubits m) n (by omega) h tail')):=by
      change (U*(cT N m hq n (by omega):Op (Bits (ao N (qubits m)))))*ᵥ_=_
      rw [← Zap]
      exact congrArg (fun b=> U*ᵥ((cT N m hq n (by omega):
        Op (Bits (ao N (qubits m))))*ᵥseed b)) aac
    have hsecond:=congrArg (fun x:Bits (ao N (qubits m)) → ℂ=> U*ᵥx)
      (ih (by omega) h tail')
    have abA:U*ᵥ(∑ p:ds (@spechtDim n),b0 n p h •
        ak (gf m (by omega) a p))=
        ∑ p:ds (@spechtDim n),b0 n p h •
          (U*ᵥbasisColumn (gf m (by omega) a p)):=by
      rw [Zbs]
      apply Zaj rfl
      intro p _
      rw [Zba]
    have hclear:Zag a t (fun _=> false)=a':=
      clearPrefixArray_succ (qubits m) n hn tail (au (qubits m) v.val)
    let f:ds (@spechtDim (n+1)) → (Bits (ao N (qubits m)) → ℂ):=
      fun p=> ak (gf m hn a' p)
    have hstep (p:ds (@spechtDim n)):
        U*ᵥbasisColumn (gf m (by omega) a p)=
        ∑ z:ed p.1,b1 p.1 z (v,p.2.1) •
          f ⟨z.1.val,(z.2,bT p.1 z.1.val z.1.property p.2.2)⟩:=by
      have hh:=Kp t hm hq p.1 p.2.1 p.2.2 a v
        (Tz (qubits m) n hn tail (au (qubits m) v.val))
      refine hh.trans ?_
      apply Zaj rfl
      intro z _
      exact congrArg (fun b:Fin N → Bits (qubits m)=> b1 p.1 z (v,p.2.1) •
        ak (gf m hn b
          ⟨z.1.val,(z.2,bT p.1 z.1.val z.1.property p.2.2)⟩)) hclear
    have hsum:(∑ p:ds (@spechtDim n),b0 n p h •
        (U*ᵥbasisColumn (gf m (by omega) a p)))=
        ∑ p:ds (@spechtDim n),b0 n p h •
          (∑ z:ed p.1,b1 p.1 z (v,p.2.1) •
            f ⟨z.1.val,(z.2,bT p.1 z.1.val z.1.property p.2.2)⟩):=by
      apply Zaj rfl
      intro p _
      exact congrArg (fun x:Bits (ao N (qubits m)) → ℂ=> b0 n p h •x) (hstep p)
    have hg:mc n (v,h)=g:=(bY n).apply_symm_apply g
    have hfinal:=congrArg (fun g':Zae (Fin (n+1))=>
      ∑ p:ds (@spechtDim (n+1)),b0 (n+1) p g' •f p) hg
    exact hfirst.trans (hsecond.trans (abA.trans (hsum.trans
      ((It n v h f).trans hfinal))))
end
section
open Matrix
open scoped Matrix ComplexConjugate
lemma BU {a b c:Type} [Fintype a] [Fintype b] [Fintype c]
    [DecidableEq a] [DecidableEq b] [DecidableEq c]
    (A:Op b) (e:a ↪ b) (f:c ↪ b) (R:Matrix c a ℂ)
    (h:∀ j,A*ᵥbasisColumn (e j)=∑ i,R i j •ak (f i)):
    A*aa e=aa f*R:=by
  ext i j
  have hleft:(A*aa e)*ᵥbasisColumn j=A*ᵥbasisColumn (e j):=by
    rw [← Zap,inclusionMatrix_mulVec_basisColumn]
  have hright:=yj f R j
  have hh:=hleft.trans ((h j).trans hright.symm)
  have he:=congrFun hh i
  simpa only [matrix_mulVec_basisColumn] using he
end
section
set_option maxHeartbeats 1200000
open Matrix
open scoped Matrix ComplexConjugate
open BooleanPrograms
lemma FO (N m:ℕ) (hq:N < 2^qubits m):
    j5 N m hq=cT N m hq N le_rfl*
      en N (qubits m) N le_rfl:=by
  rw [I7,GW]
  exact Zdm
lemma N8 (N m:ℕ) (hm:N ≤ m) (hq:N < 2^qubits m)
    (g:Zae (Fin N)) (tail:Fin N → Bits (qubits m)):
    (j5 N m hq:Op (Bits (ao N (qubits m))))*ᵥ
      ak (aY (qubits m) (ZaE N) emptyYoungTableau emptyYoungTableau
        (aN (qubits m) N le_rfl g tail))=
      ∑ p:ds (@spechtDim N),b0 N p g •
        ak (gf m le_rfl (f1 (qubits m) N tail) p):=by
  let Q:Op (Bits (ao N (qubits m))):=cT N m hq N le_rfl
  let C:Op (Bits (ao N (qubits m))):=en N (qubits m) N le_rfl
  let input:=ak (aY (qubits m) (ZaE N) emptyYoungTableau emptyYoungTableau
    (aN (qubits m) N le_rfl g tail))
  have hM:(j5 N m hq:Op (Bits (ao N (qubits m))))=Q*C:=
    congrArg (fun U:Zab (Bits (ao N (qubits m))) ℂ=>
      (U:Op (Bits (ao N (qubits m))))) (FO N m hq)
  have hfirst:(j5 N m hq:Op (Bits (ao N (qubits m))))*ᵥinput=
      Q*ᵥ(C*ᵥinput):=by
    rw [hM,← Zap]
  have hsecond:=congrArg (fun x:Bits (ao N (qubits m)) → ℂ=> Q*ᵥx)
    (Lx (qubits m) hq.le N le_rfl g tail)
  exact hfirst.trans (hsecond.trans (N6 hm hq N le_rfl g tail))
lemma Wx {N q:ℕ} (tail:Fin N → Bits q):f1 q N tail=(fun _ _=> false):=by
  funext i
  simp only [f1,if_pos i.isLt]
end
section
set_option maxHeartbeats 800000
open Matrix
open scoped Matrix ComplexConjugate
end
section
open Matrix
open BooleanPrograms
lemma Qy (N m q:ℕ) (h:qubits m=q) (hm:N ≤ m) (hq:N < 2^qubits m)
    (g:Zae (Fin N)):
    (qn N m q h hq:Op (Bits (ao N q)))*ᵥ
      ak (aY q (ZaE N) emptyYoungTableau emptyYoungTableau
        (fun i=> au q (g i).val))=
      ∑ p:ds (@spechtDim N),b0 N p g •
        ak (aY q le_rfl (bg p.1 p.2.1) (bg p.1 p.2.2) (fun _ _=> false)):=by
  cases h
  have H:=N8 N m hm hq g (fun _ _=> false)
  have ha:aN (qubits m) N le_rfl g (fun _ _=> false)=
      (fun i=> au (qubits m) (g i).val):=by
    funext i
    simp only [aN,dif_pos i.isLt]
  rw [ha] at H
  simpa only [qn,gf,Wx] using H
end
section
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
end
section
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
end
section
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma KJ {n r:ℕ} (q:ℕ) (x:Bits (n*r)) (j:Fin n) (k:Fin q):
    oC q x j k=Zay (iB x j).val k.val:=
  wordStableSelect x j (fun i=> Zay i.val k.val)
end
section
open BooleanPrograms
lemma JJ {n r:ℕ} (q:ℕ) (x:Bits (n*r)) (j:Fin n):
    cu (fN q x) j=au q (iB x j).val:=by
  funext k
  change oC q x (finProdFinEquiv.symm (finProdFinEquiv (j,k))).1
    (finProdFinEquiv.symm (finProdFinEquiv (j,k))).2=_
  rw [Zah]
  exact KJ q x j k
lemma xY {n r:ℕ} (x:Bits (n*r)):
    fk (iB x) (b6 x)=x:=by
  apply lu
  intro i
  rw [ud,wordSortedEncoding_row,Zbu]
end
section
open BooleanPrograms
lemma AG (n r q:ℕ) (hq:n ≤ 2^q) (x:Bits (n*r)):
    fN q x=aW n q hq (iB x):=by
  apply lu
  intro i
  rw [JJ,xy]
end
section
end
section
open BooleanPrograms
lemma zM (n r d:ℕ):Zdc (@bZ n r d):=by
  intro x
  refine ⟨(tw x,iB x.val),ZaC ?_⟩
  exact xY x.val
end
section
open BooleanPrograms
lemma O2 {n r d:ℕ} (hd:d ≤ 2^r) (x:Word n d) (g:Zae (Fin n))
    (hg:fk g (c_ r x)=c_ r x):∀ i,x (g i)=x i:=by
  have H:=(tI g (c_ r x)).mp hg
  intro i
  apply Zak
  have h:=congrArg af (H i)
  rw [pO,pO,bL ((x (g i)).isLt.trans_le hd),
    bL ((x i).isLt.trans_le hd)] at h
  exact h
lemma ON {n r d:ℕ}
    (x y:bJ n r d×Zae (Fin n))
    (he:bZ x=bZ y):x.1=y.1:=by
  apply ZaC
  apply ZaC
  have h:=congrArg (fun z:gC n r d=> b6 z.val) he
  change b6 (fk x.2 x.1.val.val)=b6 (fk y.2 y.1.val.val) at h
  rwa [th,th,x.1.property,y.1.property] at h
lemma Ew {n r:ℕ} (beta:Bits (n*r)) (g h:Zae (Fin n))
    (he:fk g beta=fk h beta):fk (h⁻¹*g) beta=beta:=by
  rw [qQ,he,← qQ,inv_mul_cancel,wordBitsAction_one]
end
section
lemma LZ {n r:ℕ} {V:Type} [AddCommMonoid V] [Module ℂ V]
    (beta y:Bits (n*r)) (r₀:Zae (Fin n)) (he:fk r₀ beta=y)
    (v:Zae (Fin n) → V):
    (∑ h:cL (cu beta),a9 (cL (cu beta)) • v (r₀*h.val))=
      ∑ g:l8 beta y,a9 (l8 beta y) • v g.val:=by
  let E:=wordCosetFiberTargetEquiv beta y r₀ he
  rw [Bx E]
  exact E.sum_comp (fun g=> a9 (l8 beta y) • v g.val)
end
section
lemma KO {n r d:ℕ} {V:Type} [AddCommMonoid V] [Module ℂ V]
    (x:gC n r d) (v:bJ n r d×Zae (Fin n) → V):
    (∑ g:l8 (b6 x.val) x.val,
      a9 (l8 (b6 x.val) x.val) • v (tw x,g.val))=
    ∑ z:{z:bJ n r d×Zae (Fin n) // bZ z=x},
      a9 {z:bJ n r d×Zae (Fin n) // bZ z=x} • v z.val:=by
  let E:=(sortedBoundedWordFiberEquiv x).symm
  rw [Bx E]
  exact E.sum_comp (fun z=>
    a9 {z:bJ n r d×Zae (Fin n) // bZ z=x} • v z.val)
end
section
open Matrix
open BooleanPrograms
lemma Gk (n r:ℕ) (hn:0 < n) (hq:n ≤ 2^(qubits n+1))
    (y beta:Bits (n*r)) (R tmp:Bits (n*(qubits n+1))):
    (wordCosetStabilizerUnitary n r hn:Op (Bits (aD n r (qubits n+1))))*ᵥ
      ak (bw y R beta (fun _=> false) (fun _=> false) tmp)=
      ∑ g:cL (cu beta),a9 (cL (cu beta)) •
        ak (bw y R beta (aW n (qubits n+1) hq g.val) (fun _=> false) tmp):=by
  apply CM (d2 n r (qubits n+1))
    (fp n r hn n le_rfl)
    (bw y R beta (fun _=> false) (fun _=> false) tmp)
    (fun g:cL (cu beta)=>
      bw y R beta (aW n (qubits n+1) hq g.val) (fun _=> false) tmp)
    (bt beta (fun _ _=> false))
    (fun g:cL (cu beta)=>
      bt beta (fun i=> au (qubits n+1) (g.val i).val))
    (fun _=> a9 (cL (cu beta)))
  · intro i
    exact Bf y beta R (fun _=> false) tmp i
  · intro g i
    rw [Bf]
    have he:cu (aW n (qubits n+1) hq g.val)=
        (fun i=> au (qubits n+1) (g.val i).val):=by
      funext i
      exact xy n (qubits n+1) hq g.val i
    rw [he]
  · intro g j
    exact Eu y beta R _ _ tmp j
  · exact NA n r hn beta
end
section
open Matrix
open BooleanPrograms
lemma d5 {W:Type} [Fintype W] {a b:ℕ}
    (input:Fin a → W) (target:W → Option (Fin b)) (f:Bits a → Bits b)
    (hd:∀ k,target (input k)=none) (x:W → Bool):
    o1 input target f hd (aI (Zaf W) x)=
      aI (Zaf W) (eO input target f x):=by
  funext i
  change (match target ((Zaf W).symm i) with
    | none=> x ((Zaf W).symm i)
    | some j=> ZaG (x ((Zaf W).symm i))
        (f (fun k=> x ((Zaf W).symm (Zaf W (input k)))) j))=_
  simp only [Zah]
  rfl
end
section
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma GI (n q:ℕ) (hq:n ≤ 2^q) (g:Zae (Fin n)) (i:Fin n) (k:Fin q):
    pP (aW n q hq g) i k=Zay (g.symm i).val k.val:=by
  have H (j:Fin n):mZ (cu (aW n q hq g) j) (au q i.val)=true ↔ j=g.symm i:=by
    rw [xy,PJ,bL ((g j).isLt.trans_le hq),bL (i.isLt.trans_le hq)]
    constructor
    · intro h
      have he:g j=i:=Zak h
      exact g.injective (he.trans (g.apply_symm_apply i).symm)
    · rintro rfl
      rw [Zbu]
  unfold pP
  rw [Zbw (g.symm i)]
  · rw [(H _).mpr rfl]
    rfl
  · intro j hj hne
    have hz:mZ (cu (aW n q hq g) j) (au q i.val)=0:=
      Bool.eq_false_iff.mpr (fun h=> hne ((H j).mp h))
    rw [hz,zero_mul]
  · simp
lemma Am (n q:ℕ) (hq:n ≤ 2^q) (g:Zae (Fin n)):
    q2 (aW n q hq g)=aW n q hq g⁻¹:=by
  apply lu
  intro i
  funext k
  change pP (aW n q hq g)
    (finProdFinEquiv.symm (finProdFinEquiv (i,k))).1 (finProdFinEquiv.symm (finProdFinEquiv (i,k))).2=_
  rw [Zah,GI]
  exact (congrFun (xy n q hq g⁻¹ i) k).symm
end
section
open BooleanPrograms
lemma XQ {n r q:ℕ} (z:Bits (n*r+n*q)) (i:Fin n):
    cu (qN z) i=qV
      (fun a:Fin n×Fin r=> z ((finProdFinEquiv a).castAdd (n*q)))
      (fun k:Fin q=> z ((finProdFinEquiv (i,k)).natAdd (n*r))):=by
  funext k
  unfold cu qN
  rw [Zah]
lemma PK (n r q:ℕ) (hq:n ≤ 2^q) (x:Bits (n*r)) (g:Zae (Fin n)):
    qN (Zao x (aW n q hq g))=fk g⁻¹ x:=by
  apply lu
  intro i
  rw [XQ,ud]
  simp only [ZaS,ZaT]
  change qV (fun a:Fin n×Fin r=> cu x a.1 a.2)
    (cu (aW n q hq g) i)=_
  rw [xy]
  exact Uc (fun a:Fin n×Fin r=> cu x a.1 a.2) (g i) hq
end
section
open BooleanPrograms
lemma Q5 (a b:ℕ) (x:Bits a) (y:Bits b):wA a b (Zao x y)=x:=by
  funext i
  change Zao x y (i.castAdd b)=x i
  exact ZaS i
lemma S5 (a b:ℕ) (x:Bits a) (y:Bits b):wB a b (Zao x y)=y:=by
  funext i
  change Zao x y (i.natAdd a)=y i
  exact ZaT i
end
section
open BooleanPrograms
lemma GH (n q:ℕ) (hq:n ≤ 2^q) (g h:Zae (Fin n)):
    i9 (Zao (aW n q hq g) (aW n q hq h))=
      aW n q hq (g⁻¹*h):=by
  unfold i9
  rw [Q5,S5,Am,permutationArrayProduct_correct]
lemma Bd (n r q:ℕ) (hq:n ≤ 2^q) (x:Bits (n*r)) (g:Zae (Fin n)):
    la (Zao x (aW n q hq g))=fk g x:=by
  unfold la
  rw [Q5,S5,Am,PK,inv_inv]
end
section
open BooleanPrograms
attribute [-simp] Fin.natAdd_eq_addNat
lemma PR {n r q:ℕ} (y:Bits (n*r)) (R:Bits (n*q)) (beta:Bits (n*r))
    (g:Bits (n*q)) (work:g_ n q → Bool) (tmp:Bits (n*q)):
    (fun i=> fy y R beta g work tmp (tD i))=Zao R g:=by
  funext i
  refine Zao (fun j=> ?_) (fun j=> ?_) i <;>
    simp [tD,fy,vv,te]
lemma Rc {n r q:ℕ} (y:Bits (n*r)) (R:Bits (n*q)) (beta:Bits (n*r))
    (g:Bits (n*q)) (work:g_ n q → Bool) (tmp:Bits (n*q)):
    (fun i=> fy y R beta g work tmp (t_ i))=Zao R tmp:=by
  funext i
  refine Zao (fun j=> ?_) (fun j=> ?_) i <;>
    simp [t_,fy,vv,cosetTempWire]
lemma Es {n r q:ℕ} (y:Bits (n*r)) (R:Bits (n*q)) (beta:Bits (n*r))
    (g:Bits (n*q)) (work:g_ n q → Bool) (tmp:Bits (n*q)):
    (fun i=> fy y R beta g work tmp (r2 i))=Zao beta g:=by
  funext i
  refine Zao (fun j=> ?_) (fun j=> ?_) i <;>
    simp [r2,fy,uy,te]
end
section
open BooleanPrograms
lemma wordCosetRecoverCanonical_correct (n r q:ℕ) (hq:n ≤ 2^q)
    (beta y:Bits (n*r)) (g:Zae (Fin n)) (hg:fk g beta=y):
    jz (Zao beta (aW n q hq g))=
      fN q y:=by
  unfold jz
  rw [Bd,hg]
end
section
attribute [-simp] Fin.natAdd_eq_addNat BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma Iu {n r q:ℕ} (y:Bits (n*r))
    (g:Bits (n*q)) (work:g_ n q → Bool) (tmp:Bits (n*q)):
    qw n r q (bw y (fun _=> false) (fun _=> false) g work tmp)=
      bw y (fN q y) (b6 y) g work tmp:=by
  rw [qw,bw,d5]
  apply congrArg (aI (Zaf _))
  funext w
  rcases w with i|(i|(i|(i|(i|i)))) <;>
    simp [eO,v7,vJ,fy,vj]
lemma Fm {n r q:ℕ} (y beta:Bits (n*r))
    (R g:Bits (n*q)) (work:g_ n q → Bool):
    pk n r q (bw y R beta g work (fun _=> false))=
      bw y R beta g work (iW (Zao R g)):=by
  rw [pk,bw,d5]
  apply congrArg (aI (Zaf _))
  funext w
  simp only [eO,PR]
  rcases w with i|(i|(i|(i|(i|i)))) <;> simp [v5,fy]
lemma Iv {n r q:ℕ} (y beta:Bits (n*r))
    (R tmp:Bits (n*q)) (work:g_ n q → Bool):
    m0 n r q
      (bw y R beta (i9 (Zao R tmp)) work tmp)=
      bw y R beta (fun _=> false) work tmp:=by
  rw [m0,bw,d5]
  apply congrArg (aI (Zaf _))
  funext w
  simp only [eO,Rc]
  rcases w with i|(i|(i|(i|(i|i)))) <;> simp [vS,fy]
lemma Fo {n r q:ℕ} (y beta:Bits (n*r))
    (g tmp:Bits (n*q)) (work:g_ n q → Bool):
    lQ n r q
      (bw y (jz (Zao beta g)) beta g work tmp)=
      bw y (fun _=> false) beta g work tmp:=by
  rw [lQ,bw,d5]
  apply congrArg (aI (Zaf _))
  funext w
  simp only [eO,Es]
  rcases w with i|(i|(i|(i|(i|i)))) <;> simp [u4,fy]
lemma LX {n r q:ℕ} (beta:Bits (n*r))
    (R g tmp:Bits (n*q)) (work:g_ n q → Bool):
    oh n r q
      (bw (la (Zao beta g)) R beta g work tmp)=
      bw (fun _=> false) R beta g work tmp:=by
  rw [oh,bw,d5]
  apply congrArg (aI (Zaf _))
  funext w
  simp only [eO,Es]
  rcases w with i|(i|(i|(i|(i|i)))) <;> simp [wd,fy]
end
section
open BooleanPrograms
lemma JK {n r q:ℕ} (y beta:Bits (n*r))
    (R g tmp:Bits (n*q)) (work:g_ n q → Bool):
    nP n r q (bw y R beta g work tmp)=bw y R beta tmp work g:=by
  change tp n r q (bw y R beta g work tmp)=_
  funext i
  obtain ⟨w,rfl⟩:=(Zaf (o9 n r q)).surjective i
  simp only [tp,bw,aI,ZaQ,Zah]
  rcases w with i|(i|(i|(i|(i|i)))) <;> rfl
end
section
open BooleanPrograms
lemma Fn (n r q:ℕ) (hq:n ≤ 2^q) (y:Bits (n*r))
    (h:cL (cu (b6 y))):
    iL n r q
      (bw y (fN q y) (b6 y)
        (aW n q hq h.val) (fun _=> false) (fun _=> false))=
      bw (fun _=> false) (fun _=> false) (b6 y)
        (aW n q hq (iB y*h.val)) (fun _=> false) (fun _=> false):=by
  let R:=iB y
  let beta:=b6 y
  let gamma:=R*h.val
  have hg:fk gamma beta=y:=by
    change fk (R*h.val) beta=y
    rw [qQ,(tI h.val beta).mpr h.property]
    exact xY y
  have hdiv:i9
      (Zao (aW n q hq R) (aW n q hq gamma))=
      aW n q hq h.val:=by
    rw [GH]
    simp only [gamma,inv_mul_cancel_left]
  have aef:jz
      (Zao beta (aW n q hq gamma))=fN q y:=
    wordCosetRecoverCanonical_correct n r q hq beta y gamma hg
  have hraw:la (Zao beta (aW n q hq gamma))=y:=by
    rw [Bd,hg]
  simp only [iL,Zbi]
  rw [Fm,AG n r q hq,
    permutationArrayProduct_correct]
  change oh n r q (lQ n r q
    (nP n r q (m0 n r q
      (bw y (aW n q hq R) beta (aW n q hq h.val)
        (fun _=> false) (aW n q hq gamma)))))=_
  rw [← hdiv,Iv,JK]
  rw [← AG n r q hq y,← aef,Fo]
  simpa only [hraw] using LX beta (fun _=> false)
    (aW n q hq gamma) (fun _=> false) (fun _=> false)
end
section
open Matrix
lemma Su (n r:ℕ) (hn:0 < n) (hq:n ≤ 2^(qubits n+1)) (y:Bits (n*r)):
    (lv n r hn:Op (Bits (aD n r (qubits n+1))))*ᵥ
      ak (bw y (fun _=> false) (fun _=> false) (fun _=> false) (fun _=> false) (fun _=> false))=
      ∑ g:l8 (b6 y) y,
        a9 (l8 (b6 y) y) •
          ak (bw (fun _=> false) (fun _=> false) (b6 y)
            (aW n (qubits n+1) hq g.val) (fun _=> false) (fun _=> false)):=by
  have Hsort:=Iu (q:=qubits n+1) y (fun _=> false) (fun _=> false) (fun _=> false)
  have aa9:(ah (iL n r (qubits n+1)):
      Op (Bits (aD n r (qubits n+1))))*ᵥ
      (∑ h:cL (cu (b6 y)),a9 (cL (cu (b6 y))) •
        ak (bw y (fN (qubits n+1) y) (b6 y)
          (aW n (qubits n+1) hq h.val) (fun _=> false) (fun _=> false)))=
      ∑ h:cL (cu (b6 y)),a9 (cL (cu (b6 y))) •
        ak (bw (fun _=> false) (fun _=> false) (b6 y)
          (aW n (qubits n+1) hq (iB y*h.val)) (fun _=> false) (fun _=> false)):=by
    rw [Zbs]
    apply Zaj rfl
    intro h _
    rw [Zba,de,Fn]
  rw [lv,BP,de,Hsort,BP,Gk n r hn hq,aa9]
  exact LZ (b6 y) y (iB y)
    (xY y)
    (fun g=> ak (bw (fun _=> false) (fun _=> false) (b6 y)
      (aW n (qubits n+1) hq g) (fun _=> false) (fun _=> false)))
end
section
open Matrix
open scoped ComplexConjugate
lemma Lg {a b:Type*} [Fintype a] [Fintype b] [DecidableEq a]
    (M:Matrix b a ℂ) (hM:Mᴴ*M=1) (x y:a → ℂ):
    (∑ i:b,star ((M*ᵥx) i)*(M*ᵥy) i)=∑ j:a,star (x j)*y j:=by
  change star (M*ᵥx) ⬝ᵥ (M*ᵥy)=star x ⬝ᵥ y
  rw [ZeT,ZeU,Matrix.vecMul_vecMul,hM,Matrix.vecMul_one]
end
section
open Matrix
open scoped ComplexConjugate
lemma ZZ {G X:Type} [Fintype G] (pi:G → X) (hp:Zdc pi) (x:X):
    0 < jT pi x:=by
  obtain ⟨g,hg⟩:=hp x
  exact Finset.card_pos.mpr ⟨g,Finset.mem_filter.mpr ⟨Zat _,hg⟩⟩
lemma Ku {G X:Type} [Fintype G] (pi:G → X) (hp:Zdc pi) (x:X):
    (Zac (jT pi x:ℝ):ℂ)≠0:=by
  exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (by exact_mod_cast ZZ pi hp x))
lemma Y9 {G X:Type} [Fintype G] (pi:G → X) (x:X):
    (Zac (jT pi x:ℝ):ℂ)*(Zac (jT pi x:ℝ):ℂ)=(jT pi x:ℂ):=by
  rw [←ZcZ,ZeS (ZbU _),Complex.ofReal_natCast]
lemma Vh {G X:Type} [Fintype G] [Fintype X] (pi:G → X)
    (hp:Zdc pi):(cr pi)ᴴ*cr pi=1:=by
  ext x y
  simp only [Zav,ZaH,cr,Zbc]
  by_cases hxy:x=y
  · subst y
    rw [if_pos rfl]
    have hs:(∑ g:G,star (if pi g=x then (Zac (jT pi x:ℝ):ℂ)⁻¹ else 0)*
        (if pi g=x then (Zac (jT pi x:ℝ):ℂ)⁻¹ else 0))=
        (jT pi x:ℂ)*((Zac (jT pi x:ℝ):ℂ)⁻¹*(Zac (jT pi x:ℝ):ℂ)⁻¹):=by
      have ZF (g:G):
          star (if pi g=x then (Zac (jT pi x:ℝ):ℂ)⁻¹ else 0)*
            (if pi g=x then (Zac (jT pi x:ℝ):ℂ)⁻¹ else 0)=
          if pi g=x then (Zac (jT pi x:ℝ):ℂ)⁻¹*(Zac (jT pi x:ℝ):ℂ)⁻¹ else 0:=by
        by_cases hg:pi g=x <;> simp [hg,Zcs]
      simp_rw [ZF]
      rw [←Zfo]
      simp only [Zci,ZbY,nsmul_eq_mul,jT]
    rw [hs,←mul_inv,←Y9 pi x]
    exact mul_inv_cancel₀ (mul_ne_zero (Ku pi hp x) (Ku pi hp x))
  · rw [if_neg hxy]
    apply ZcW
    intro g _
    by_cases hx:pi g=x
    · have hy:pi g≠y:=fun he=>hxy (hx.symm.trans he)
      rw [if_neg hy,mul_zero]
    · rw [if_neg hx,star_zero,zero_mul]
lemma Yk {G X:Type} [Fintype G] [Fintype X] (pi:G → X)
    (hp:Zdc pi) (f:G → ℂ) (hf:∀ g h,pi g=pi h → f g=f h):
    ∃ a:X → ℂ,cr pi *ᵥ a=f:=by
  let s:X → G:=fun x=>(hp x).choose
  have hs:∀ x,pi (s x)=x:=fun x=>(hp x).choose_spec
  let a:X → ℂ:=fun x=>(Zac (jT pi x:ℝ):ℂ)*f (s x)
  refine ⟨a,?_⟩
  funext g
  change (∑ x:X,cr pi g x*a x)=f g
  rw [Zbw (pi g)]
  · rw [cr,if_pos rfl]
    dsimp only [a]
    rw [←mul_assoc,inv_mul_cancel₀ (Ku pi hp (pi g)),one_mul]
    exact hf _ _ (hs (pi g))
  · intro x _ hx
    rw [cr,if_neg (Zbg hx),zero_mul]
  · intro h
    exact (h (Zat _)).elim
lemma ML {G X:Type} [Fintype G] [Fintype X] (pi:G → X)
    (hp:Zdc pi) (f:G → ℂ) (hf:∀ g h,pi g=pi h → f g=f h):
    (cr pi*(cr pi)ᴴ)*ᵥ f=f:=by
  obtain ⟨a,ha⟩:=Yk pi hp f hf
  rw [←ha,Zap,Zad,Vh pi hp,ZaO]
end
section
open Matrix
lemma Ff {G X:Type} [Fintype G] (pi:G → X) (x:X):
    jT pi x=Zaa {g:G // pi g=x}:=(Fintype.card_subtype _).symm
lemma W7 {G X:Type} [Fintype G] [Fintype X] [DecidableEq G] [DecidableEq X]
    (pi:G → X) (x:X):
    cr pi*ᵥbasisColumn x=
      ∑ g:{g:G // pi g=x},a9 {g:G // pi g=x} • ak g.val:=by
  rw [matrix_mulVec_basisColumn]
  funext g
  simp only [Zcn,Zco,smul_eq_mul,ak]
  by_cases hg:pi g=x
  · rw [Zbw (⟨g,hg⟩:{g:G // pi g=x})]
    · simp only [cr,if_pos hg,if_true,mul_one,a9,Ff,← Nat.card_eq_fintype_card]
    · intro h hh hne
      have hgh:g≠h.val:=by intro he;exact hne (ZaC he.symm)
      rw [if_neg hgh,mul_zero]
    · simp
  · have hgh (h:{g:G // pi g=x}):g≠h.val:=fun he=> hg (he ▸ h.property)
    simp only [cr,if_neg hg,if_neg (hgh _),mul_zero,Zbh]
end
section
open Matrix
lemma KC (n r d:ℕ) (hn:0 < n) (hq:n ≤ 2^(qubits n+1)):
    (lv n r hn:Op (Bits (aD n r (qubits n+1))))*
      aa (dy n r d (qubits n+1))=
      aa (p3 n r d (qubits n+1) hq)*cr (@bZ n r d):=by
  apply BU
  intro x
  let e:=p3 n r d (qubits n+1) hq
  calc
    _=∑ g:l8 (b6 x.val) x.val,
        a9 (l8 (b6 x.val) x.val) •
          ak (e (tw x,g.val)):=Su n r hn hq x.val
    _=∑ g:{g:bJ n r d×Zae (Fin n) // bZ g=x},
        a9 {g:bJ n r d×Zae (Fin n) // bZ g=x} •
          ak (e g.val):=KO x (fun g=> ak (e g))
    _=aa e*ᵥ(cr (@bZ n r d)*ᵥbasisColumn x):=by
      rw [W7,Zbs]
      simp only [Zba,inclusionMatrix_mulVec_basisColumn]
    _=_:=by
      rw [Zap]
      exact yj e (cr (@bZ n r d)) x
end
section
lemma Yu {nu:YoungDiagram} (p:aT nu) (k:ℕ) (hk:k∈m3 p):
    k ≤ nu.cells.card:=by
  induction p with
  | empty=>simp only [m3,Zfq] at hk;subst k;exact ZaE _
  | @snoc lam nu p h hs ih=>
    rcases Finset.mem_insert.mp hk with he|hmem
    · exact he.le
    · exact (ih hmem).trans hs.le
lemma K1 {nu:YoungDiagram} (p:aT nu)
    (i:Fin nu.cells.card) (hi:i.val+1 < nu.cells.card)
    (he:aG p i=aG p ⟨i.val+1,hi⟩):
    i.val+1∉m3 p:=by
  induction p with
  | empty=>exact Zdw i
  | @snoc lam nu p h hs ih=>
    intro abh
    rcases Finset.mem_insert.mp abh with hc|hc
    · omega
    have hle:=Yu p (i.val+1) hc
    have abB:i.val < lam.cells.card:=by omega
    dsimp only [aG] at he
    rw [dif_pos abB] at he
    by_cases hj:i.val+1 < lam.cells.card
    · rw [dif_pos hj] at he
      exact ih ⟨i.val,abB⟩ hj he hc
    · rw [dif_neg hj] at he
      have hlo:=dt p ⟨i.val,abB⟩
      omega
end
section
lemma Gq {nu:YoungDiagram} (p:aT nu) (j:ℕ)
    (hj:j < (a5 p).length):∃ i:Fin nu.cells.card,aG p i=j:=by
  induction p with
  | empty=>change j < 0 at hj;omega
  | @snoc lam nu p h hs ih=>
    by_cases acU:j < (a5 p).length
    · obtain ⟨i,hi⟩:=ih acU
      refine ⟨⟨i.val,i.isLt.trans hs⟩,?_⟩
      dsimp only [aG]
      rw [dif_pos i.isLt]
      exact hi
    · have hlast:j=(a5 p).length:=by change j < (a5 p).length+1 at hj;omega
      refine ⟨⟨lam.cells.card,hs⟩,?_⟩
      dsimp only [aG]
      rw [dif_neg (lt_irrefl _)]
      exact hlast.symm
end
section
open Matrix
open scoped ComplexConjugate
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
end
section
open QAlgorithms.Papers.Independent.Renew46.P26
end
section
end
section
end
section
lemma K0 {nu mu:YoungDiagram} (p:aT nu)
    (q:aT mu) (hn:nu.cells.card=mu.cells.card)
    (hl:(a5 p).length=(a5 q).length)
    (hw:∀ (i:Fin nu.cells.card) (j:Fin mu.cells.card),i.val=j.val →
      aG p i=aG q j):
    a5 p=a5 q:=by
  induction p generalizing mu with
  | empty=>
    cases q with
    | empty=>rfl
    | snoc q h hs=>simp only [a5,Zbp,ZaD] at hl;omega
  | @snoc lam nu p h hs ih=>
    cases q with
    | empty=>simp only [a5,Zbp,ZaD] at hl;omega
    | @snoc kap mu q hq hqs=>
      have hlen:(a5 p).length=(a5 q).length:=by
        simpa only [a5,ZaD,Nat.add_right_cancel_iff] using hl
      have acq:lam.cells.card=kap.cells.card:=by
        by_contra he
        rcases lt_or_gt_of_ne he with hlt|hgt
        · let i:Fin nu.cells.card:=⟨lam.cells.card,hs⟩
          let j:Fin mu.cells.card:=⟨lam.cells.card,hlt.trans hqs⟩
          have hh:=hw i j rfl
          have hqval:=dt q ⟨lam.cells.card,hlt⟩
          change (if hi:lam.cells.card < lam.cells.card then aG p ⟨lam.cells.card,hi⟩ else (a5 p).length)=
            (if hj:lam.cells.card < kap.cells.card then aG q ⟨lam.cells.card,hj⟩ else (a5 q).length) at hh
          rw [dif_neg (lt_irrefl _),dif_pos hlt] at hh
          omega
        · let i:Fin nu.cells.card:=⟨kap.cells.card,hgt.trans hs⟩
          let j:Fin mu.cells.card:=⟨kap.cells.card,hqs⟩
          have hh:=hw i j rfl
          have hpval:=dt p ⟨kap.cells.card,hgt⟩
          change (if hi:kap.cells.card < lam.cells.card then aG p ⟨kap.cells.card,hi⟩ else (a5 p).length)=
            (if hj:kap.cells.card < kap.cells.card then aG q ⟨kap.cells.card,hj⟩ else (a5 q).length) at hh
          rw [dif_pos hgt,dif_neg (lt_irrefl _)] at hh
          omega
      have hword:∀ (i:Fin lam.cells.card) (j:Fin kap.cells.card),i.val=j.val →
          aG p i=aG q j:=by
        intro i j hij
        have hh:=hw ⟨i.val,i.isLt.trans hs⟩ ⟨j.val,j.isLt.trans hqs⟩ hij
        dsimp only [aG] at hh
        rw [dif_pos i.isLt,dif_pos j.isLt] at hh
        exact hh
      change (nu.cells.card-lam.cells.card)::a5 p=
        (mu.cells.card-kap.cells.card)::a5 q
      apply congrArg₂ List.cons
      · omega
      · exact ih q acq hlen hword
end
section
lemma P5 {nu:YoungDiagram} {d:ℕ} (A:Finset (Fin d)) (p:ji nu A.card)
    (j:Fin (a5 p.val).length):fQ A p j∈A:=
  ((A.orderIsoOfFin rfl) (ZaI p.property j)).property
lemma Ny {nu:YoungDiagram} {d:ℕ} (A:Finset (Fin d)) (p:ji nu A.card)
    (a:Fin d):a∈A ↔ ∃ j:Fin (a5 p.val).length,fQ A p j=a:=by
  constructor
  · intro ha
    let j:=(A.orderIsoOfFin rfl).symm ⟨a,ha⟩
    refine ⟨ZaI p.property.symm j,?_⟩
    change ((A.orderIsoOfFin rfl) (ZaI p.property (ZaI p.property.symm j))).val=a
    simp only [Fin.cast_cast,ZeO]
    exact congrArg Subtype.val ((A.orderIsoOfFin rfl).apply_symm_apply ⟨a,ha⟩)
  · rintro ⟨j,rfl⟩
    exact P5 A p j
lemma Hq {nu:YoungDiagram} {d:ℕ} (A:Finset (Fin d)) (p:ji nu A.card)
    (a:Fin d):a∈A ↔ ∃ i:Fin nu.cells.card,gF A p i=a:=by
  rw [Ny A p a]
  constructor
  · rintro ⟨j,hj⟩
    obtain ⟨i,hi⟩:=Gq p.val j.val j.isLt
    refine ⟨i,?_⟩
    have hc:(⟨aG p.val i,dt p.val i⟩:Fin (a5 p.val).length)=j:=Zak hi
    change fQ A p ⟨aG p.val i,dt p.val i⟩=a
    rw [hc,hj]
  · rintro ⟨i,hi⟩
    exact ⟨⟨aG p.val i,dt p.val i⟩,hi⟩
lemma Mc {nu:YoungDiagram} {d:ℕ} {A B:Finset (Fin d)}
    (p:ji nu A.card) (q:ji nu B.card)
    (h:gF A p=gF B q):A=B:=by
  ext a
  rw [Hq A p a,Hq B q a,h]
lemma Nx {nu:YoungDiagram} {d:ℕ} (A:Finset (Fin d))
    (p q:ji nu A.card) (h:gF A p=gF A q):
    a5 p.val=a5 q.val:=by
  apply K0 p.val q.val rfl (p.property.trans q.property.symm)
  intro i j hij
  have he:=congrFun h i
  have hji:j=i:=Zak hij.symm
  subst j
  have hh:ZaI p.property ⟨aG p.val i,dt p.val i⟩=
      ZaI q.property ⟨aG q.val i,dt q.val i⟩:=
    (A.orderEmbOfFin rfl).injective he
  exact congrArg ZaV hh
end
section
open Matrix
open scoped ComplexConjugate
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
lemma emptyStandardTableau_subsingleton:Subsingleton (SYT (⊥:YoungDiagram)):=by
  refine ⟨fun T U=>ZaC (ZaC (funext (fun i=>?_)))⟩
  have hi:=i.isLt
  simp only [ZdJ,Zeh] at hi
  omega
lemma VQ {nu:YoungDiagram} (p:aT nu) (B:ℕ) (hB:nu.cells.card ≤ B):
    (∑ T:SYT nu,star (bB p B hB T)*bB p B hB T)=1:=by
  induction p generalizing B with
  | empty=>
    letI:=emptyStandardTableau_subsingleton
    have Tm:Zaa (SYT (⊥:YoungDiagram))=1:=Fintype.card_eq_one_iff.mpr
      ⟨vo ⊥,fun T=>ZcR _ _⟩
    simp only [bB,star_one,one_mul,Zci,ZbY,Tm,one_smul]
  | snoc p h hs ih=>
    change (∑ T,star ((bV _ _ B hB *ᵥ bB p B _) T)*
      (bV _ _ B hB *ᵥ bB p B _) T)=1
    rw [Lg _ (EG h B hB)]
    exact ih B ((Zby h.1).trans hB)
end
section
open Matrix
open scoped ComplexConjugate
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
lemma KX {lam nu:YoungDiagram} (B:ℕ) (hB:nu.cells.card ≤ B)
    (f:SYT lam → ℂ) (T:SYT nu) (h:(bV lam nu B hB *ᵥ f) T≠0):
    ∃ S:SYT lam,eG S.val T.val ∧ f S≠0:=by
  change (∑ S:SYT lam,(ax S.val T.val B hB:ℂ)*f S)≠0 at h
  obtain ⟨S,hS,ZF⟩:=Finset.exists_ne_zero_of_sum_ne_zero h
  have hcoeff:ax S.val T.val B hB≠0:=by
    intro hz
    exact (mul_ne_zero_iff.mp ZF).1 (by rw [hz,ZeI])
  exact ⟨S,xr S.val T.val B hB hcoeff,(mul_ne_zero_iff.mp ZF).2⟩
lemma Bl {lam nu:YoungDiagram} (hs:lam.cells.card ≤ nu.cells.card)
    (B:ℕ) (hB:nu.cells.card ≤ B) (f:SYT lam → ℂ) (T:SYT nu)
    (h:(bV lam nu B hB *ᵥ f) T≠0):
    tableauShape (aQ T.val lam.cells.card hs)=lam:=by
  obtain ⟨S,⟨h',he⟩,hS⟩:=KX B hB f T h
  exact (congrArg tableauShape he).trans S.property
lemma FB {N:ℕ} (T:YoungTableau N) {s t:ℕ}
    (h:s=t) (hs:s ≤ N) (ht:t ≤ N):
    tableauShape (aQ T s hs)=tableauShape (aQ T t ht):=by
  cases h
  rfl
end
section
set_option maxHeartbeats 800000
open Matrix
open scoped ComplexConjugate
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
lemma Nw {nu:YoungDiagram} (p:aT nu)
    (B:ℕ) (hB:nu.cells.card ≤ B) (q:aT nu)
    (ZT:a5 p=a5 q):
    (∑ T:SYT nu,star (bB p B hB T)*bB q B hB T)=if p=q then 1 else 0:=by
  induction p generalizing B with
  | empty=>
    cases q with
    | empty=>rw [if_pos rfl];exact VQ .empty B hB
    | snoc q h hs=>simp only [ZdJ,Zeh] at hs;omega
  | @snoc lam nu p h hs ih=>
    cases q with
    | empty=>simp only [ZdJ,Zeh] at hs;omega
    | @snoc mu nu q hq hsq=>
      change (nu.cells.card-lam.cells.card)::a5 p=
        (nu.cells.card-mu.cells.card)::a5 q at ZT
      have hgap:=(List.cons.inj ZT).1
      have htail:=(List.cons.inj ZT).2
      have Tm:lam.cells.card=mu.cells.card:=by omega
      have hpB:lam.cells.card ≤ B:=(Zby h.1).trans hB
      have hqB:mu.cells.card ≤ B:=(Zby hq.1).trans hB
      by_cases hshape:lam=mu
      · subst mu
        have abI:HorizontalStripChain.snoc p h hs=HorizontalStripChain.snoc q hq hsq ↔ p=q:=by
          constructor
          · intro he
            cases he
            rfl
          · rintro rfl
            rfl
        simp only [bB]
        rw [Lg _ (EG h B hB)]
        simpa only [abI] using ih B hpB q htail
      · have abI:HorizontalStripChain.snoc p h hs≠HorizontalStripChain.snoc q hq hsq:=
          fun he=>hshape (congrArg stripChainPrevious he)
        rw [if_neg abI]
        apply ZcW
        intro T _
        dsimp only [bB]
        by_cases hpT:(bV lam nu B hB *ᵥ bB p B hpB) T=0
        · rw [hpT,star_zero,zero_mul]
        · have hqT:(bV mu nu B hB *ᵥ bB q B hqB) T=0:=by
            by_contra hqT
            have hleft:=Bl (Zby h.1) B hB
              (bB p B hpB) T hpT
            have hright:=Bl (Zby hq.1) B hB
              (bB q B hqB) T hqT
            exact hshape (hleft.symm.trans
              ((FB T.val Tm _ _).trans hright))
          rw [hqT,mul_zero]
end
section
open Matrix
open scoped ComplexConjugate
open GTAlternating.Bases
lemma Np {nu:YoungDiagram} {d:ℕ} (word:Fin nu.cells.card → Fin d)
    (B:ℕ) (hB:nu.cells.card ≤ B):
    (n6 word B hB)ᴴ*n6 word B hB=1:=by
  ext p q
  rcases p with ⟨⟨A,p⟩,hp⟩
  rcases q with ⟨⟨D,q⟩,hq⟩
  have hA:A=D:=Mc p q (hp.trans hq.symm)
  subst D
  have hw:=Nx A p q (hp.trans hq.symm)
  have H:=Nw p.val B hB q.val hw
  by_cases he:p.val=q.val
  · have hpq:p=q:=ZaC he
    subst q
    simpa only [Zav,ZaH,n6,Zev,if_pos rfl,if_true] using H
  · have hf:(⟨⟨A,p⟩,hp⟩:u8 nu d word)≠⟨⟨A,q⟩,hq⟩:=by
      intro h
      exact he (congrArg (fun z:u8 nu d word=> z.val.2.val) h)
    simpa only [Zav,ZaH,n6,Zbc,if_neg he,if_neg hf] using H
end
section
open Matrix
open scoped ComplexConjugate
open GTAlternating.Bases
lemma Jv {nu:YoungDiagram} {d B:ℕ} (hB:nu.cells.card ≤ B)
    (p q:aB nu d) (hword:gF p.1 p.2=gF q.1 q.2):
    ((oc nu d B hB)ᴴ*oc nu d B hB) p q=if p=q then 1 else 0:=by
  have H:=congrArg (fun M:Op (u8 nu d (gF p.1 p.2))=>
      M ⟨p,rfl⟩ ⟨q,hword.symm⟩) (Np (gF p.1 p.2) B hB)
  simpa only [Zav,ZaH,n6,oc,
    Zbc,Subtype.mk.injEq] using H
end
section
lemma TZ {n r d:ℕ} (hd:d ≤ 2^r) (lam:Shape n)
    {A D:Finset (Fin d)} (p:ji lam.val A.card) (q:ji lam.val D.card)
    (he:dx hd lam A p=dx hd lam D q):
    gF A p=gF D q:=by
  have hb:=congrArg (fun z:bJ n r d=> z.val) he
  have hw:pM lam A p=pM lam D q:=(bs n r d hd).injective hb
  funext i
  have h:=congrFun hw (ZaI lam.property.1 i)
  simpa only [pM,Fin.cast_cast,ZeO,id_eq] using h
end
section
open Matrix
open scoped ComplexConjugate
lemma RL {A B R:Type} [Fintype B] [DecidableEq B] [Fintype R]
    (label:A → B) (M:Matrix R A ℂ) (a b:A):
    ((cy label M)ᴴ*cy label M) a b=
      if label a=label b then (Mᴴ*M) a b else 0:=by
  simp only [Zav,ZaH,cy]
  rw [Zbx]
  rw [Zbw (label a)]
  · by_cases he:label a=label b
    · simp only [if_pos rfl,if_pos he,if_true]
    · simp only [if_pos rfl,if_neg he,mul_zero,Zbh]
  · intro c hc hne
    simp only [if_neg hne,star_zero,zero_mul,Zbh]
  · simp
lemma Bs {A B R:Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype R]
    (label:A → B) (M:Matrix R A ℂ)
    (h:∀ a b,label a=label b → (Mᴴ*M) a b=if a=b then 1 else 0):
    (cy label M)ᴴ*cy label M=1:=by
  ext a b
  rw [RL]
  by_cases he:label a=label b
  · rw [if_pos he,h a b he]
    rfl
  · have hab:a≠b:=fun hh=> he (congrArg label hh)
    rw [if_neg he,Zbc,if_neg hab]
end
section
open Matrix
open scoped ComplexConjugate
lemma Pq {A R:Type} [Fintype R] (V:Matrix R A ℂ):
    (V.map (starRingEnd ℂ))ᴴ*V.map (starRingEnd ℂ)=(Vᴴ*V).map (starRingEnd ℂ):=by
  ext a b
  simp only [Zav,ZaH,Zem,starRingEnd_apply,star_star,star_sum,star_mul]
  apply Zaj rfl
  intro r _
  exact mul_comm _ _
lemma H7 {L:Type} [Fintype L] [DecidableEq L]
    (d:L → ℕ) (A:L → Type) [∀ l,Fintype (A l)] [∀ l,DecidableEq (A l)]
    (V:(l:L) → Matrix (Fin (d l)) (A l) ℂ):
    (bP d A V)ᴴ*bP d A V=
      Zbq (fun l=> Zam (1:Op (Fin (d l)))
        (((V l)ᴴ*V l).map (starRingEnd ℂ))):=by
  unfold bP
  rw [Zgn,← ZeP]
  apply congrArg Zbq
  funext l
  simp only [Zam,Zen,Zdj,
    ← Zds,ZaF,Pq]
end
section
open Matrix
open scoped ComplexConjugate
lemma labelledFourierMultiplicity_isometry {L B:Type} [Fintype L] [DecidableEq L] [Fintype B] [DecidableEq B]
    (d:L → ℕ) (A:L → Type) [∀ l,Fintype (A l)] [∀ l,DecidableEq (A l)]
    (label:(l:L) → A l → B) (V:(l:L) → Matrix (Fin (d l)) (A l) ℂ)
    (hV:∀ l a b,label l a=label l b → ((V l)ᴴ*V l) a b=if a=b then 1 else 0):
    (dE d A label V)ᴴ*dE d A label V=1:=by
  apply Bs
  rintro ⟨l,i,a⟩ ⟨k,j,b⟩ he
  change label l a=label k b at he
  rw [H7]
  by_cases hl:l=k
  · subst k
    simp only [ZcK,Zam,ZbL,
      Zem,starRingEnd_apply,hV l a b he,Zbc]
    by_cases hi:i=j <;> by_cases hab:a=b <;>
      simp [hi,hab,Sigma.mk.inj_iff,heq_eq_eq,ZbM]
  · have hf:(⟨l,(i,a)⟩:n1 d A)≠⟨k,(j,b)⟩:=
      fun h=> hl (congrArg ZcI h)
    simp only [Zej,dif_neg hl,if_neg hf]
end
section
open GTAlternating.Bases
lemma UQ {n d:ℕ} (hn:0 < n) (hd:1 ≤ d) (kap:SpechtModel n):
    Zaa (vM n d)=Zaa (Word n d):=by
  have h:=Hk kap (c8 n d)
  simp_rw [L5 hn hd kap] at h
  simp only [vM,Zef]
  simp_rw [ZaL,←qT,←weylDim_eq_card_boundedSemistandard]
  exact h
lemma Ot {n d:ℕ} (hn:0 < n) (hd:1 ≤ d) (kap:SpechtModel n):
    Zaa (uf n d)=Zaa (Word n d):=
  (ZcF (tableauSchurEquivAlphabetStrip n d)).symm.trans (UQ hn hd kap)
end
section
open Matrix
open scoped ComplexConjugate
lemma shapeStripMatrix_gram {n r d:ℕ} (hd:d ≤ 2^r) (lam:Shape n)
    (p q:aB lam.val d)
    (he:dx hd lam p.1 p.2=dx hd lam q.1 q.2):
    ((e6 lam d)ᴴ*e6 lam d) p q=if p=q then 1 else 0:=by
  unfold e6
  rw [ZbK,el]
  exact Jv lam.property.1.le p q (TZ hd lam p.2 q.2 he)
lemma Hv (n r d:ℕ) (hd:d ≤ 2^r):
    (bm n r d hd)ᴴ*bm n r d hd=1:=
  labelledFourierMultiplicity_isometry _ _ _ _ (fun lam p q he=> shapeStripMatrix_gram hd lam p q he)
lemma WG {n r d:ℕ} (hn:0 < n) (hd:1 ≤ d) (hfit:d ≤ 2^r) (kap:SpechtModel n):
    Zaa (gY n d)=Zaa (gC n r d):=by
  let E:gY n d ≃ uf n d:=
    Equiv.sigmaCongrRight (fun lam=> Zcm (aK lam).symm (ZaB _))
  exact (ZcF E).trans ((Ot hn hd kap).trans
    (ZcF (bs n r d hfit)))
end
section
open Matrix
open scoped ComplexConjugate
lemma zS {A B R S:Type}
    [Fintype A] [Fintype B] [Fintype R] [Fintype S] [DecidableEq B]
    (D:Matrix S R ℂ) (label:A → B) (M:Matrix R A ℂ):
    Zam (1:Op B) D*cy label M=
      cy label (D*M):=by
  ext ⟨b,s⟩ a
  simp only [Zav,Zam,ZbL,Zbc,
    cy,Zbx,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_irrel,Zbh,ZdD,Zat,if_true]
  by_cases h:b=label a
  · simp only [if_pos h]
  · simp only [if_neg h,mul_zero,Zbh]
end
section
open Matrix
open scoped ComplexConjugate
lemma HM {G L:Type} [Group G] [Fintype G] (d:L → ℕ)
    (r:(l:L) → G →* Zab (Fin (d l)) ℂ)
    (l:L) (i:Fin (d l)) (v:Fin (d l) → ℂ) (g h:G)
    (hv:(r l h:Op (Fin (d l)))*ᵥv=v):
    nE d r l i v (g*h)=nE d r l i v g:=by
  simp only [nE,map_mul,ZbA,←Zap,hv]
end
section
open Matrix
open scoped ComplexConjugate
lemma S8 {G L:Type} [Group G] [Fintype G] [Fintype L]
    (d:L → ℕ) (r:(l:L) → G →* Zab (Fin (d l)) ℂ)
    (l:L) (i:Fin (d l)) (v:Fin (d l) → ℂ):
    (eM d r)ᴴ*ᵥ(aa (ql d l i)*ᵥ(fun j=>star (v j)))=
      nE d r l i v:=by
  rw [Zap,wG]
  funext g
  let A:Op (Fin (d l)):=r l g
  let N:ℂ:=bE (G:=G) (d l)
  change (∑ j:Fin (d l),star (N*A i j)*star (v j))=star N*star (∑ j:Fin (d l),A i j*v j)
  rw [star_sum,ZaM]
  apply Zaj rfl
  intro j _
  simp only [star_mul]
  ring
end
section
open Matrix
open scoped ComplexConjugate
lemma FM {L:Type} [Fintype L] [DecidableEq L]
    (d:L → ℕ) (A:L → Type) [∀ l,Fintype (A l)]
    (V:(l:L) → Matrix (Fin (d l)) (A l) ℂ) (l:L) (i:Fin (d l)) (a:A l):
    (fun row=>bP d A V row ⟨l,(i,a)⟩)=
      aa (ql d l i)*ᵥ(fun j=>star (V l j a)):=by
  funext row
  rcases row with ⟨k,j,z⟩
  by_cases hk:k=l
  · subst k
    have he (t:Fin (d l)):(⟨l,(j,z)⟩:ds d)=ql d l i t ↔ j=i ∧ z=t:=by
      constructor
      · intro h
        exact Prod.mk.inj (eq_of_heq (Sigma.mk.inj h).2)
      · rintro ⟨rfl,rfl⟩
        rfl
    simp only [bP,ZcK,Zam,
      ZbL,Zbc,Zem,starRingEnd_apply,
      ZbH,dotProduct,aa,he]
    by_cases hj:j=i
    · simp only [hj,if_true,true_and,one_mul,ite_mul,one_mul,zero_mul,Zcg,ZdD,Zat,if_true]
    · simp only [hj,if_false,false_and,zero_mul,Zbh]
  · have he (t:Fin (d l)):(⟨k,(j,z)⟩:ds d)≠ql d l i t:=
      fun h=>hk (congrArg ZcI h)
    simp only [bP,Zej,dif_neg hk,
      ZbH,dotProduct,aa,if_neg (he _),zero_mul,Zbh]
lemma HN {G L:Type} [Group G] [Fintype G] [Fintype L] [DecidableEq L]
    (d:L → ℕ) (r:(l:L) → G →* Zab (Fin (d l)) ℂ)
    (A:L → Type) [∀ l,Fintype (A l)]
    (V:(l:L) → Matrix (Fin (d l)) (A l) ℂ) (l:L) (i:Fin (d l)) (a:A l):
    (fun g=>((eM d r)ᴴ*bP d A V) g ⟨l,(i,a)⟩)=
      nE d r l i (fun j=>V l j a):=by
  change (eM d r)ᴴ*ᵥ(fun row=>bP d A V row ⟨l,(i,a)⟩)=_
  rw [FM]
  exact S8 d r l i (fun j=>V l j a)
end
section
open Matrix
open scoped ComplexConjugate
lemma yZ (n r d:ℕ):
    c2 n r d*(c2 n r d)ᴴ=1:=by
  unfold c2
  simp only [Zam]
  rw [Zen,Zdj,← Zds,
    ZaF,JI,ZfF]
lemma Ai {n r d:ℕ} (hd:d ≤ 2^r)
    (beta:bJ n r d) (g:Zae (Fin n))
    (lam:Shape n) (i:Fin (spechtDim lam)) (p:aB lam.val d):
    ((c2 n r d)ᴴ*bm n r d hd) (beta,g) ⟨lam,(i,p)⟩=
      if beta=dx hd lam p.1 p.2 then
        nE (@spechtDim n) (fun l=> aX l) lam i (fun j=> e6 lam d j p) g else 0:=by
  unfold c2 bm dE
  simp only [Zam,Zen,Zdj]
  change (Zam (1:Op (bJ n r d)) ((b0 n)ᴴ)*
    cy (fun a:gY n d=> dx hd a.1 a.2.2.1 a.2.2.2)
      (bP (@spechtDim n) (fun l=> aB l.val d) (fun l=> e6 l d)))
        (beta,g) ⟨lam,(i,p)⟩=_
  rw [zS]
  change (if beta=dx hd lam p.1 p.2 then
    (((b0 n)ᴴ)*bP (@spechtDim n)
      (fun l=> aB l.val d) (fun l=> e6 l d)) g ⟨lam,(i,p)⟩ else 0)=_
  split_ifs
  · exact congrFun (HN (@spechtDim n) (fun l=> aX l)
      (fun l=> aB l.val d) (fun l=> e6 l d) lam i p) g
  · rfl
end
section
open Matrix
open BooleanPrograms
lemma KL (n r:ℕ) (hn:0 < n) (hq:n ≤ 2^(qubits n+1))
    (beta:Bits (n*r)) (g:Zae (Fin n)):
    (kc n r hn:Op (Bits (aD n r (qubits n+1))))*ᵥ
      ak (bw (fun _=> false) (fun _=> false) beta
        (aW n (qubits n+1) hq g) (fun _=> false) (fun _=> false))=
      ∑ p:ds (@spechtDim n),b0 n p g •
        ak (uO (fun _=> false) beta (fun _=> false) (fun _=> false)
          (u2 n (qubits n+1) hq p)):=by
  rw [← PS hq (fun _=> false) beta (fun _=> false) (fun _=> false) g]
  exact lifted_sumFrame_preparation (uB n r (qubits n+1))
    (wordCosetOuterBits (fun _=> false) beta (fun _=> false) (fun _=> false))
    (qn n (2*n) (qubits n+1) (uV hn) (kB hn).2)
    _ (fun p=> b0 n p g) (fun p=> u2 n (qubits n+1) hq p)
    (Qy n (2*n) (qubits n+1) (uV hn) (kB hn).1
      (kB hn).2 g)
lemma boundedCosetFourierUnitary_intertwines (n r d:ℕ) (hn:0 < n) (hq:n ≤ 2^(qubits n+1)):
    (kc n r hn:Op (Bits (aD n r (qubits n+1))))*
      aa (p3 n r d (qubits n+1) hq)=
      aa (b_ n r d (qubits n+1) hq)*c2 n r d:=by
  apply BU
  rintro ⟨beta,g⟩
  change (kc n r hn:Op (Bits (aD n r (qubits n+1))))*ᵥ
    ak (bw (fun _=> false) (fun _=> false) beta.val.val
      (aW n (qubits n+1) hq g) (fun _=> false) (fun _=> false))=_
  rw [KL n r hn hq beta.val.val g]
  simp only [Zbx,c2,Zam,ZbL,Zbc]
  rw [Zbw beta]
  · simp only [if_true,one_mul]
    rfl
  · intro b hb hne
    simp only [if_neg hne,zero_mul,zero_smul,Zbh]
  · simp
end
section
open BooleanPrograms QAlgorithms.Papers.Independent.Renew46.P26
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
end
section
open BooleanPrograms QAlgorithms.Papers.Independent.Renew46.P26
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
end
section
open BooleanPrograms QAlgorithms.Papers.Independent.Renew46.P26
end
section
open BooleanPrograms QAlgorithms.Papers.Independent.Renew46.P26
end
section
open BooleanPrograms QAlgorithms.Papers.Independent.Renew46.P26
end
section
end
section
end
section
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
end
section
end
section
end
section
open BooleanPrograms
end
section
namespace BooleanPrograms
attribute [-simp] bool_false bool_true
end BooleanPrograms
end
section
namespace BooleanPrograms
end BooleanPrograms
end
section
open BooleanPrograms
end
section
end
section
end
section
set_option maxHeartbeats 400000
open BooleanPrograms
end
section
open Matrix
open scoped ComplexConjugate
open BooleanPrograms
end
section
open Matrix
open scoped ComplexConjugate ENNReal
open BooleanPrograms
end
section
set_option maxHeartbeats 600000
open Matrix
open scoped ComplexConjugate ENNReal
open BooleanPrograms
variable {ι:Type} {F n L r:ι → ℕ}
end
section
open BooleanPrograms
end
section
open BooleanPrograms
end
section
end
section
open Matrix
open scoped ComplexConjugate
end
section
end
section
open Matrix
open scoped ComplexConjugate
open BooleanPrograms
end
section
open Matrix
open scoped ComplexConjugate
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
end
section
open Matrix
open scoped ComplexConjugate
open BooleanPrograms
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate
open BooleanPrograms
end
section
open Matrix
open scoped ComplexConjugate
open BooleanPrograms
end
section
open Matrix
open scoped ComplexConjugate
open BooleanPrograms
end
section
open Matrix
open scoped ComplexConjugate ENNReal
end
section
set_option maxHeartbeats 600000
open Matrix
open scoped ComplexConjugate ENNReal
open BooleanPrograms
variable {ι:Type} {F n q r:ι → ℕ}
end
section
open Matrix
open scoped ComplexConjugate ENNReal
end
section
set_option maxHeartbeats 600000
open Matrix
open scoped ComplexConjugate ENNReal
variable {ι:Type} {F B N r:ι → ℕ}
end
section
open Matrix
open scoped ComplexConjugate
open BooleanPrograms
end
section
open Matrix
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases BooleanPrograms
end
section
set_option maxHeartbeats 800000
end
section
open Matrix
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases BooleanPrograms
end
section
open Matrix
open scoped ComplexConjugate
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
end
section
open Matrix
open GTAlternating.Bases
end
section
set_option maxHeartbeats 800000
open Matrix
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases BooleanPrograms
end
section
set_option maxHeartbeats 800000
open Matrix
open GTAlternating.Bases BooleanPrograms
end
section
open Matrix
open GTAlternating.Bases BooleanPrograms
end
section
end
section
open Matrix
open BooleanPrograms
end
section
open Matrix
open BooleanPrograms
end
section
lemma NaturalPolynomialBound.comp {I J:Type} {B:I → ℕ} {F f:J → ℕ}
    (hf:NaturalPolynomialBound F f) (g:I → J) (hF:NaturalPolynomialBound B (fun x=> F (g x))):
    NaturalPolynomialBound B (fun x=> f (g x)):=by
  obtain ⟨c,K,hf⟩:=hf
  obtain ⟨d,L,hF⟩:=hF
  refine ⟨c*d^K,L*K,?_⟩
  intro x
  calc
    _ ≤ c*(F (g x))^K:=hf (g x)
    _ ≤ c*(d*(B x)^L)^K:=ZbD _ (ZdY (hF x) K)
    _=(c*d^K)*(B x)^(L*K):=by rw [mul_pow,pow_mul];ring
end
section
open Matrix
open BooleanPrograms QAlgorithms.Papers.Independent.Renew46.P26
end
section
open BooleanPrograms
end
section
namespace HookContent
end HookContent
end
section
namespace HookContent
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
end HookContent
end
section
namespace HookContent
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
end HookContent
end
section
namespace HookContent
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
end HookContent
end
section
namespace HookContent
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
end HookContent
end
section
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
end
section
namespace HookContent
open BooleanPrograms
end HookContent
end
section
namespace HookContent
open BooleanPrograms
end HookContent
end
section
namespace HookContent
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
end HookContent
end
section
namespace HookContent
open BooleanPrograms
end HookContent
end
section
end
section
end
section
end
section
namespace HookContent
open BooleanPrograms
end HookContent
end
section
end
section
open Matrix
end
section
open Matrix
open BooleanPrograms GTAlternating.Bases
end
section
open Matrix
open BooleanPrograms QAlgorithms.Papers.Independent.Renew46.P26
end
section
open Matrix
open BooleanPrograms QAlgorithms.Papers.Independent.Renew46.P26
end
section
open Matrix
open BooleanPrograms GTAlternating.Bases
end
section
open BooleanPrograms QAlgorithms.Papers.Independent.Renew46.P26
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate
open GTAlternating.Bases
end
section
open Matrix
open scoped ComplexConjugate
open GTAlternating.Bases
end
section
open Matrix
end
section
open Matrix
open scoped ComplexConjugate
open BooleanPrograms GTAlternating.Bases
end
section
open BooleanPrograms GTAlternating.Bases
end
section
end
section
end
section
open Matrix
open BooleanPrograms
end
section
open Matrix
open scoped ComplexConjugate
lemma AZ {G X A:Type} [Fintype G] [Fintype X] [Fintype A]
    (pi:G → X) (hp:Zdc pi) (M:Matrix G A ℂ)
    (hM:∀ a g h,pi g=pi h → M g a=M h a):
    (cr pi*(cr pi)ᴴ)*M=M:=by
  ext g a
  exact congrFun (ML pi hp (fun h=>M h a) (hM a)) g
lemma fiberFourierSynthesis_isometry {G X F A:Type}
    [Fintype G] [Fintype X] [Fintype F] [Fintype A] [DecidableEq X] [DecidableEq F] [DecidableEq A]
    (pi:G → X) (hp:Zdc pi) (U:Matrix F G ℂ)
    (hU:U*Uᴴ=1) (J:Matrix F A ℂ) (hJ:Jᴴ*J=1)
    (hconst:∀ a g h,pi g=pi h → (Uᴴ*J) g a=(Uᴴ*J) h a):
    ((cr pi)ᴴ*Uᴴ*J)ᴴ*((cr pi)ᴴ*Uᴴ*J)=1:=by
  have hfix:=AZ pi hp (Uᴴ*J) hconst
  calc
    _=Jᴴ*U*((cr pi*(cr pi)ᴴ)*(Uᴴ*J)):=by
      simp only [ZaN,Zce,Zad]
    _=Jᴴ*U*(Uᴴ*J):=by rw [hfix]
    _=Jᴴ*(U*Uᴴ)*J:=by simp only [Zad]
    _=1:=by rw [hU,ZaO,hJ]
end
section
open Matrix
open scoped ComplexConjugate
lemma LA {G X F A:Type}
    [Fintype G] [Fintype X] [Fintype F] [DecidableEq F] [Fintype A]
    (pi:G → X) (hp:Zdc pi) (U:Matrix F G ℂ) (hU:U*Uᴴ=1) (J:Matrix F A ℂ)
    (hconst:∀ a g h,pi g=pi h → (Uᴴ*J) g a=(Uᴴ*J) h a):
    U*cr pi*((cr pi)ᴴ*Uᴴ*J)=J:=by
  have hfix:=AZ pi hp (Uᴴ*J) hconst
  calc
    _=U*((cr pi*(cr pi)ᴴ)*(Uᴴ*J)):=by simp only [Zad]
    _=U*(Uᴴ*J):=by rw [hfix]
    _=(U*Uᴴ)*J:=by simp only [Zad]
    _=J:=by rw [hU,ZaF]
lemma Lh {X F A:Type} [Fintype X] [DecidableEq X] [Fintype A]
    (S:Matrix X A ℂ) (hS:S*Sᴴ=1) (T:Matrix F X ℂ) (J:Matrix F A ℂ) (h:T*S=J):
    T=J*Sᴴ:=by
  calc
    T=T*(S*Sᴴ):=by rw [hS,ZaO]
    _=(T*S)*Sᴴ:=by rw [Zad]
    _=J*Sᴴ:=by rw [h]
end
section
open Matrix
open scoped ComplexConjugate
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
lemma P1 {nu:YoungDiagram} (p:aT nu)
    (B:ℕ) (hB:nu.cells.card ≤ B) (i:Adjacent nu.cells.card)
    (abh:i.val.val+1∉m3 p):
    dj i *ᵥ bB p B hB=bB p B hB:=by
  induction p generalizing B with
  | empty=>
    have hi:=i.property
    simp only [ZdJ,Zeh] at hi
    omega
  | @snoc lam nu p h hs ih=>
    have hpB:lam.cells.card ≤ B:=(Zby h.1).trans hB
    change dj i *ᵥ (bV lam nu B hB *ᵥ bB p B hpB)=
      bV lam nu B hB *ᵥ bB p B hpB
    by_cases ac4:lam.cells.card ≤ i.val.val
    · rw [Zap,Fu h B hB i ac4]
    · have hcross:i.val.val+1≠lam.cells.card:=by
        intro he
        apply abh
        rw [he]
        exact ZeB (TU p)
      have hold:i.val.val+1 < lam.cells.card:=by omega
      let j:Adjacent lam.cells.card:=⟨⟨i.val.val,by omega⟩,hold⟩
      have ade:j.val.val+1∉m3 p:=by
        intro hh
        exact abh (ZeB hh)
      have hext:nc (Zby h.1) j=i:=by apply ZaC;rfl
      have hint:=Ns h B hB j (bB p B hpB)
      rw [hext] at hint
      rw [hint,ih B hpB j ade]
end
section
attribute [local instance] Classical.propDecidable
lemma Vo {A B:Type} [Fintype A] [DecidableEq A] (color:A → B)
    (H:Submonoid (Zae A))
    (acQ:∀ a b,color a=color b → Zbv a b∈H)
    (g:Zae A) (hg:∀ a,color (g a)=color a):g∈H:=by
  suffices hh:∀ m:ℕ,∀ g:Zae A,g.support.card=m →
      (∀ a,color (g a)=color a) → g∈H from hh _ g rfl hg
  intro m
  induction m using Zfu with
  | h m ih=>
    intro g Tm hg
    by_cases he:∀ a,g a=a
    · have hg1:g=1:=ZcU he
      rw [hg1]
      exact H.one_mem
    · obtain ⟨a,ha⟩:=not_forall.mp he
      have hsmall:(Zbv a (g a)*g).support.card < m:=
        (Equiv.Perm.card_support_swap_mul ha).trans_eq Tm
      have hp:∀ b,color ((Zbv a (g a)*g) b)=color b:=by
        intro b
        rw [Zfw,Equiv.apply_swap_eq_self ((hg a).symm)]
        exact hg b
      have hrest:=ih _ hsmall (Zbv a (g a)*g) rfl hp
      have hm:=H.mul_mem (acQ a (g a) (hg a).symm) hrest
      simpa only [←mul_assoc,Equiv.swap_mul_self,mul_one,one_mul] using hm
lemma WE {B:Type} [PartialOrder B] {n:ℕ}
    (color:Fin (n+1) → B) (hc:Monotone color) (H:Submonoid (Zae (Fin (n+1))))
    (acs:∀ j:Fin n,color j.castSucc=color j.succ → Zbv j.castSucc j.succ∈H)
    (i j:Fin (n+1)) (he:color i=color j):Zbv i j∈H:=by
  by_cases hij:i=j
  · subst j
    rw [Equiv.swap_self]
    exact H.one_mem
  wlog aa3:i < j generalizing i j
  · rw [Equiv.swap_comm]
    exact this j i he.symm (Zbg hij) (lt_of_le_of_ne (le_of_not_gt aa3) (Zbg hij))
  induction j using Fin.induction with
  | zero=>exact (Fin.not_lt_zero i aa3).elim
  | succ j ih=>
    have hle:i ≤ j.castSucc:=Fin.le_castSucc_iff.mpr aa3
    have hm:color i=color j.castSucc:=le_antisymm (hc hle)
      ((hc (show j.castSucc ≤ j.succ from by change j.val ≤ j.val+1;omega)).trans_eq he.symm)
    have ac3:color j.castSucc=color j.succ:=hm.symm.trans he
    have hmem:=acs j ac3
    obtain rfl|hlt:=hle.eq_or_lt
    · exact hmem
    rw [Equiv.swap_comm,←Equiv.swap_mul_swap_mul_swap (y:=j.castSucc) hlt.ne aa3.ne]
    exact H.mul_mem (H.mul_mem hmem (ih hm hlt.ne hlt)) hmem
lemma P_ {B:Type} [PartialOrder B] {n:ℕ}
    (color:Fin n → B) (hc:Monotone color) (H:Submonoid (Zae (Fin n)))
    (acs:∀ j:Fin (n-1),∀ hj:j.val+1 < n,
      color ⟨j.val,by omega⟩=color ⟨j.val+1,hj⟩ →
      Zbv ⟨j.val,by omega⟩ ⟨j.val+1,hj⟩∈H)
    (g:Zae (Fin n)) (hg:∀ i,color (g i)=color i):g∈H:=by
  apply Vo color H _ g hg
  intro a b hab
  cases n with
  | zero=>exact Zdw a
  | succ n=>
    apply WE color hc H _ a b hab
    intro j hj
    exact acs (ZaI (by omega) j) (by omega) hj
end
section
open Matrix
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
lemma D4 {nu:YoungDiagram} (p:aT nu)
    (B:ℕ) (hB:nu.cells.card ≤ B) (g:Zae (Fin nu.cells.card))
    (hg:∀ i,aG p (g i)=aG p i):
    fx nu nu.cells.card rfl g*ᵥstripChainVector p B hB=bB p B hB:=by
  let v:=bB p B hB
  let H:Submonoid (Zae (Fin nu.cells.card)):=
    {carrier:={g | fx nu nu.cells.card rfl g*ᵥv=v}
     one_mem':=by simp only [Set.mem_setOf_eq,map_one,ZbW]
     mul_mem':=by
       intro g h hg hh
       change fx nu nu.cells.card rfl (g*h)*ᵥv=v
       rw [map_mul,←Zap,hh,hg]}
  have acs:∀ j:Fin (nu.cells.card-1),∀ hj:j.val+1 < nu.cells.card,
      aG p ⟨j.val,by omega⟩=aG p ⟨j.val+1,hj⟩ →
      Zbv ⟨j.val,by omega⟩ ⟨j.val+1,hj⟩∈H:=by
    intro j hj he
    let i:Adjacent nu.cells.card:=⟨⟨j.val,by omega⟩,hj⟩
    have abh:i.val.val+1∉m3 p:=K1 p i.val i.property he
    have hfix:=P1 p B hB i abh
    have abw:Zbv (⟨j.val,by omega⟩:Fin nu.cells.card) ⟨j.val+1,hj⟩=adjacentPerm i:=by
      apply ZcU
      intro k
      change Zbv (⟨j.val,by omega⟩:Fin nu.cells.card) ⟨j.val+1,hj⟩ k=Zbv i.val (nextPosition i) k
      rfl
    change fx nu nu.cells.card rfl _*ᵥv=v
    rw [abw,Jw]
    exact hfix
  exact P_ (aG p) (stripChainPositionColor_monotone p) H acs g hg
end
section
open Matrix
lemma UW {A B:Type} [Fintype A] [Fintype B] (e:A ≃ B)
    (M:Op A) (v:A → ℂ):
    Zai e e M*ᵥ(fun j=>v (e.symm j))=fun i=>(M*ᵥv) (e.symm i):=by
  funext i
  change (∑ j:B,M (e.symm i) (e.symm j)*v (e.symm j))=∑ j:A,M (e.symm i) j*v j
  exact e.symm.sum_comp (fun j=>M (e.symm i) j*v j)
end
section
open Matrix
open GTAlternating.Bases
lemma B_ {nu:YoungDiagram} (p:aT nu)
    (n:ℕ) (hn:nu.cells.card=n) (B:ℕ) (hB:nu.cells.card ≤ B)
    (g:Zae (Fin n))
    (hg:∀ i,aG p (ZaI hn.symm (g i))=
      aG p (ZaI hn.symm i)):
    fx nu n hn g*ᵥstripChainVector p B hB=bB p B hB:=by
  subst n
  simp only [ZeO,id_eq] at hg
  exact D4 p B hB g hg
lemma DZ {n:ℕ} (lam:Shape n) (weights:List ℕ)
    (B:ℕ) (hB:n ≤ B) (p:vU lam.val weights) (g:Zae (Fin n))
    (hg:∀ i,aG p.val (ZaI lam.property.1.symm (g i))=
      aG p.val (ZaI lam.property.1.symm i)):
    (aX lam g:Op (Fin (spechtDim lam)))*ᵥ
      (fun j=>po lam weights B hB j p)=
        (fun j=>po lam weights B hB j p):=by
  change Zai (aK lam) (aK lam)
    (fx lam.val n lam.property.1 g)*ᵥ
      (fun j=>bB p.val B _ ((aK lam).symm j))=
        (fun j=>bB p.val B _ ((aK lam).symm j))
  rw [UW,B_ p.val n lam.property.1 B _ g hg]
end
section
open Matrix
lemma OS {n r d:ℕ} (hd:d ≤ 2^r) (lam:Shape n)
    (p:aB lam.val d) (g:Zae (Fin n))
    (hg:fk g (dx hd lam p.1 p.2).val.val=(dx hd lam p.1 p.2).val.val):
    (aX lam g:Op (Fin (spechtDim lam)))*ᵥ(fun j=> e6 lam d j p)=
      (fun j=> e6 lam d j p):=by
  have hw:=O2 hd (pM lam p.1 p.2) g hg
  have hc:∀ i,aG p.2.val (ZaI lam.property.1.symm (g i))=
      aG p.2.val (ZaI lam.property.1.symm i):=by
    intro i
    have he:=hw i
    change fQ p.1 p.2
      ⟨aG p.2.val (ZaI lam.property.1.symm (g i)),dt _ _⟩=
        fQ p.1 p.2
      ⟨aG p.2.val (ZaI lam.property.1.symm i),dt _ _⟩ at he
    exact congrArg ZaV ((fQ p.1 p.2).injective he)
  have H:=DZ lam (a5 p.2.val) n le_rfl
    (⟨p.2.val,rfl⟩:vU lam.val (a5 p.2.val)) g hc
  simpa only [e6,oc,po,stripWeightPathMatrix,
    ZbZ,ZaY,ZfH,ZdU] using H
end
section
open Matrix
open scoped ComplexConjugate
lemma yo (n r d:ℕ) (hd:d ≤ 2^r)
    (a:gY n d)
    (x y:bJ n r d×Zae (Fin n))
    (he:bZ x=bZ y):
    ((c2 n r d)ᴴ*bm n r d hd) x a=
      ((c2 n r d)ᴴ*bm n r d hd) y a:=by
  rcases x with ⟨beta,g⟩
  rcases y with ⟨gamma,h⟩
  have hb:beta=gamma:=ON (beta,g) (gamma,h) he
  subst gamma
  rcases a with ⟨lam,i,p⟩
  rw [Ai,Ai]
  by_cases hl:beta=dx hd lam p.1 p.2
  · rw [if_pos hl,if_pos hl]
    have hraw:fk g beta.val.val=fk h beta.val.val:=congrArg Subtype.val he
    have hk:=Ew beta.val.val g h hraw
    have hkl:fk (h⁻¹*g) (dx hd lam p.1 p.2).val.val=
        (dx hd lam p.1 p.2).val.val:=by
      rw [← hl]
      exact hk
    have hv:=OS hd lam p (h⁻¹*g) hkl
    have H:=HM (@spechtDim n) (fun l=> aX l)
      lam i (fun j=> e6 lam d j p) h (h⁻¹*g) hv
    simpa only [mul_inv_cancel_left] using H
  · rw [if_neg hl,if_neg hl]
end
section
open Matrix
open scoped ComplexConjugate
lemma shapeStripSynthesis_isometry (n r d:ℕ) (hd:d ≤ 2^r):
    (bd n r d hd)ᴴ*bd n r d hd=1:=
  fiberFourierSynthesis_isometry (@bZ n r d) (zM n r d)
    (c2 n r d) (yZ n r d)
    (bm n r d hd) (Hv n r d hd)
    (yo n r d hd)
lemma shapeStripSynthesis_coisometry {n r d:ℕ} (hn:0 < n) (hd:1 ≤ d) (hfit:d ≤ 2^r)
    (kap:SpechtModel n):bd n r d hfit*(bd n r d hfit)ᴴ=1:=
  rectangular_coisometry_of_card_eq _ (shapeStripSynthesis_isometry n r d hfit)
    (WG hn hd hfit kap)
end
section
open Matrix
open scoped ComplexConjugate
lemma Rt {n r d:ℕ} (hn:0 < n) (hd:1 ≤ d) (hfit:d ≤ 2^r):
    c2 n r d*cr (@bZ n r d)=
      bm n r d hfit*(bd n r d hfit)ᴴ:=by
  apply Lh _ (shapeStripSynthesis_coisometry hn hd hfit (p5 n))
  exact LA (@bZ n r d) (zM n r d)
    (c2 n r d) (yZ n r d)
    (bm n r d hfit) (yo n r d hfit)
lemma Be {n r d:ℕ} (hn:0 < n) (hd:1 ≤ d)
    (hfit:d ≤ 2^r) (hq:n ≤ 2^(qubits n+1)):
    (cY n r hn:Op (Bits (aD n r (qubits n+1))))*
      aa (dy n r d (qubits n+1))=
      aa (b_ n r d (qubits n+1) hq)*
        bm n r d hfit*(bd n r d hfit)ᴴ:=by
  rw [cY,ZbA]
  rw [Zad,KC n r d hn hq,← Zad,
    boundedCosetFourierUnitary_intertwines n r d hn hq,Zad,Rt hn hd hfit,← Zad]
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate
end
section
end
section
end
section
end
section
end
section
open BooleanPrograms QAlgorithms.Papers.Independent.Renew46.P26
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
end
section
namespace HookContent
open BooleanPrograms
end HookContent
end
section
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
end
section
open Matrix
end
section
open Matrix
end
section
open Matrix
open BooleanPrograms
end
section
open Matrix
end
section
open Matrix
end
section
open Matrix
open scoped ComplexConjugate ENNReal
end
section
open Matrix
end
section
open Matrix
end
section
open Matrix
end
section
variable {I:Type} {F N r m accuracy:I → ℕ}
end
section
open BooleanPrograms
variable {I:Type} {F n r q:I → ℕ}
end
section
set_option maxHeartbeats 800000
variable {I:Type} {F N B c a:I → ℕ}
end
section
end
section
variable {I:Type} {F n r accuracy:I → ℕ}
end
section
end
section
end
section
end
section
open Matrix
end
section
open Matrix
end
section
open Matrix
open scoped ComplexConjugate
end
section
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
end
section
open Matrix
end
section
open Matrix
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
end
section
open BooleanPrograms
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open scoped Matrix ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
end
section
open Matrix
open scoped ComplexConjugate ENNReal
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate
end
section
end
section
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
end
section
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate
end
section
namespace HookContent
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
end HookContent
end
section
open Matrix
open scoped ENNReal
open BooleanPrograms
end
section
open Matrix
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
end
section
open Matrix
end
section
open scoped ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate
end
section
end
section
open Matrix
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate
lemma Kt {G L:Type} [Group G] [Fintype G] [DecidableEq G]
    [Fintype L] [DecidableEq L] (d:L → ℕ)
    (r:(l:L) → G →* Zab (Fin (d l)) ℂ) (g:G):
    eM d r*(ah (Equiv.mulLeft g):Op G)=
      ku d r g*eM d r:=by
  ext ⟨l,i,j⟩ h
  have hleft:(eM d r*(ah (Equiv.mulLeft g):Op G)) ⟨l,(i,j)⟩ h=
      eM d r ⟨l,(i,j)⟩ (g*h):=by
    simp only [Zav,eo,mul_ite,mul_one,mul_zero,
      Zcg,Zat,if_true] <;> rfl
  rw [hleft]
  simp only [ku,Zav,Zcz]
  rw [Zbw l]
  · simp only [ZcK,Zbx,Zam,
      ZbL,Zbc,mul_ite,mul_one,mul_zero,ite_mul,zero_mul,
      ZdD,Zcg,Zat,if_true]
    simp only [eM,map_mul,ZbA,Zav]
    rw [ZaM]
    apply Zaj rfl
    intro k _
    ring
  · intro k hk hne
    simp only [Zdt _ _ _ (Zbg hne),zero_mul,Zbh]
  · simp
end
section
open Matrix
lemma S7 {A B R:Type} [Fintype A] [DecidableEq B]
    (label:A → B) (M:Matrix R A ℂ) (L:Op A)
    (hL:∀ a b,label a≠label b → L a b=0):
    cy label M*L=cy label (M*L):=by
  ext ⟨b,r⟩ a
  simp only [Zav,cy]
  by_cases hb:b=label a
  · rw [if_pos hb]
    apply Zaj rfl
    intro c _
    by_cases hc:b=label c
    · rw [if_pos hc]
    · have hne:label c≠label a:=fun he=> hc (hb.trans he.symm)
      rw [hL c a hne,mul_zero,mul_zero]
  · rw [if_neg hb]
    apply ZcW
    intro c _
    by_cases hc:b=label c
    · have hne:label c≠label a:=fun he=> hb (hc.trans he)
      rw [hL c a hne,mul_zero]
    · rw [if_neg hc,zero_mul]
lemma IY {A B R:Type} [Fintype A] [Fintype B] [Fintype R] [DecidableEq B]
    (label:A → B) (M:Matrix R A ℂ) (L:Op A) (U:Op R)
    (hL:∀ a b,label a≠label b → L a b=0) (hM:M*L=U*M):
    cy label M*L=Zam (1:Op B) U*cy label M:=by
  rw [S7 label M L hL,zS,hM]
end
section
open Matrix
open scoped ComplexConjugate
lemma Cl {G L:Type} [Group G] [Fintype L] [DecidableEq L]
    (d:L → ℕ) (r:(l:L) → G →* Zab (Fin (d l)) ℂ)
    (A:L → Type) [∀ l,Fintype (A l)] [∀ l,DecidableEq (A l)]
    (V:(l:L) → Matrix (Fin (d l)) (A l) ℂ) (g:G):
    bP d A V*eD d r A g=
      ku d r g*bP d A V:=by
  unfold bP eD ku
  rw [← ZeP,← ZeP]
  apply congrArg Zbq
  funext l
  simp only [Zam,← Zds,ZaF,ZaO]
lemma CL {G L B:Type} [Group G] [DecidableEq L]
    (d:L → ℕ) (r:(l:L) → G →* Zab (Fin (d l)) ℂ)
    (A:L → Type) [∀ l,DecidableEq (A l)] (label:(l:L) → A l → B) (g:G)
    (a b:n1 d A) (h:label a.1 a.2.2≠label b.1 b.2.2):
    eD d r A g a b=0:=by
  rcases a with ⟨l,i,a⟩
  rcases b with ⟨k,j,b⟩
  by_cases hl:l=k
  · subst k
    have hab:a≠b:=by intro he;subst b;exact h rfl
    simp only [eD,ZcK,Zam,
      ZbL,Zbc,if_neg hab,mul_zero]
  · simp only [eD,Zdt _ _ _ hl]
lemma labelledFourierMultiplicity_intertwines {G L B:Type} [Group G] [Fintype L] [DecidableEq L]
    [Fintype B] [DecidableEq B] (d:L → ℕ)
    (r:(l:L) → G →* Zab (Fin (d l)) ℂ)
    (A:L → Type) [∀ l,Fintype (A l)] [∀ l,DecidableEq (A l)]
    (label:(l:L) → A l → B) (V:(l:L) → Matrix (Fin (d l)) (A l) ℂ) (g:G):
    dE d A label V*eD d r A g=
      Zam (1:Op B) (ku d r g)*dE d A label V:=by
  apply IY
  · intro a b h
    exact CL d r A label g a b h
  · exact Cl d r A V g
end
section
open Matrix
open scoped ComplexConjugate
lemma multiplicityLeftMatrix_isometry {G L:Type} [Group G] [Fintype L] [DecidableEq L]
    (d:L → ℕ) (r:(l:L) → G →* Zab (Fin (d l)) ℂ)
    (A:L → Type) [∀ l,Fintype (A l)] [∀ l,DecidableEq (A l)] (g:G):
    (eD d r A g)ᴴ*eD d r A g=1:=by
  apply Ir
  intro l
  have H:(r l g:Op (Fin (d l)))ᴴ*(r l g:Op (Fin (d l)))=1:=
    Matrix.mem_unitaryGroup_iff'.mp (r l g).property
  simp only [Zam,Zen,Zdj,
    ← Zds,ZaF,H,ZfF]
lemma MD {G L:Type} [Group G] [Fintype L] [DecidableEq L]
    (d:L → ℕ) (r:(l:L) → G →* Zab (Fin (d l)) ℂ) (g:G):
    (ku d r g)ᴴ*ku d r g=1:=
  multiplicityLeftMatrix_isometry d r (fun l=> Fin (d l)) g
end
section
lemma Hs {n r d:ℕ} (g:Zae (Fin n))
    (z:bJ n r d×Zae (Fin n)):
    bZ (jn g z)=jQ g (bZ z):=by
  apply ZaC
  exact qQ g z.2 z.1.val.val
end
section
open Matrix
lemma WA {A B:Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (s:A ≃ A) (t:B ≃ B):
    (ah (Zcm s t):Op (A×B))=
      Zam (ah s:Op A) (ah t:Op B):=by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [eo,Equiv.prodCongr_apply,ZbM,Zam,ZbL]
  by_cases ha:a=s c <;> by_cases hb:b=t d <;> simp [ha,hb]
lemma QS {A B:Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (t:B ≃ B):
    (ah (Zcm (ZaB A) t):Op (A×B))=
      Zam (1:Op A) (ah t:Op B):=by
  rw [WA,basisPermutation_refl]
end
section
open Matrix
lemma Ws {G X:Type} [Fintype G] (pi:G → X) (s:G ≃ G) (t:X ≃ X)
    (hpi:∀ z,pi (s z)=t (pi z)) (x:X):jT pi (t x)=jT pi x:=by
  simp only [Ff,← Nat.card_eq_fintype_card]
  exact (Nat.card_congr (fiberEquivOfEquiv pi s t hpi x)).symm
lemma fiberIsometry_equivariant {G X:Type} [Fintype G] [Fintype X] [DecidableEq G] [DecidableEq X]
    (pi:G → X) (s:G ≃ G) (t:X ≃ X) (hpi:∀ z,pi (s z)=t (pi z)):
    (ah s:Op G)*cr pi=cr pi*(ah t:Op X):=by
  rw [zL,zQ]
  ext z x
  change cr pi (s.symm z) x=cr pi z (t x)
  have hc:pi (s.symm z)=x ↔ pi z=t x:=by
    constructor
    · intro h
      calc
        pi z=pi (s (s.symm z)):=by rw [s.apply_symm_apply]
        _=t (pi (s.symm z)):=hpi _
        _=t x:=congrArg t h
    · intro h
      apply t.injective
      rw [← hpi,s.apply_symm_apply,h]
  unfold cr
  by_cases hz:pi z=t x
  · rw [if_pos (hc.mpr hz),if_pos hz,Ws pi s t hpi x]
  · rw [if_neg (fun h=> hz (hc.mp h)),if_neg hz]
end
section
open Matrix
open scoped ComplexConjugate
lemma NC {n:ℕ} (r d:ℕ) (g:Zae (Fin n)):
    (kZ r d g)ᴴ*kZ r d g=1:=by
  have H:=MD (@spechtDim n) (fun l=> aX l) g
  unfold kZ
  simp only [Zam,Zen,Zdj,
    ← Zds,ZaF,H,ZfF]
lemma EN {n r d:ℕ} (hd:d ≤ 2^r) (g:Zae (Fin n)):
    bm n r d hd*ml d g=
      kZ r d g*bm n r d hd:=
  labelledFourierMultiplicity_intertwines (@spechtDim n) (fun l=> aX l)
    (fun l=> aB l.val d) (fun l p=> dx hd l p.1 p.2)
    (fun l=> e6 l d) g
lemma Gx {n:ℕ} (r d:ℕ) (g:Zae (Fin n)):
    c2 n r d*(ah (@jn n r d g):
      Op (bJ n r d×Zae (Fin n)))=
      kZ r d g*c2 n r d:=by
  unfold jn
  rw [QS]
  unfold c2 kZ
  simp only [Zam,← Zds,ZaF]
  exact congrArg (fun M=> Zam (1:Op (bJ n r d)) M)
    (Kt (@spechtDim n) (fun l=> aX l) g)
lemma OT {n:ℕ} (r d:ℕ) (g:Zae (Fin n)):
    (ah (@jn n r d g):Op (bJ n r d×Zae (Fin n)))*
      cr (@bZ n r d)=
      cr (@bZ n r d)*(ah (@jQ n r d g):Op (gC n r d)):=
  fiberIsometry_equivariant (@bZ n r d) (jn g) (jQ g)
    (Hs g)
end
section
open Matrix
open scoped ComplexConjugate
lemma DG {A B:Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (U:Op A) (V:Op B) (M:Matrix A B ℂ)
    (hU:Uᴴ*U=1) (hV:V*Vᴴ=1) (hM:U*M=M*V):V*Mᴴ=Mᴴ*U:=by
  have h:=congrArg Matrix.conjTranspose hM
  simp only [ZaN] at h
  calc
    V*Mᴴ=V*Mᴴ*(Uᴴ*U):=by rw [hU,ZaO]
    _=V*(Mᴴ*Uᴴ)*U:=by simp only [Zad]
    _=V*(Vᴴ*Mᴴ)*U:=by rw [h]
    _=(V*Vᴴ)*Mᴴ*U:=by simp only [Zad]
    _=Mᴴ*U:=by rw [hV,ZaF]
end
section
open Matrix
open scoped ComplexConjugate
lemma J4 {n r d:ℕ} (hd:d ≤ 2^r) (g:Zae (Fin n)):
    (ah (@jQ n r d g):Op (gC n r d))*bd n r d hd=
      bd n r d hd*ml d g:=by
  let s:Op (bJ n r d×Zae (Fin n)):=ah (@jn n r d g)
  let t:Op (gC n r d):=ah (@jQ n r d g)
  let P:=cr (@bZ n r d)
  let F:=c2 n r d
  let J:=bm n r d hd
  let U:=kZ r d g
  let R:=ml d g
  have hs:sᴴ*s=1:=Matrix.mem_unitaryGroup_iff'.mp (ah (@jn n r d g)).property
  have ht:tᴴ*t=1:=Matrix.mem_unitaryGroup_iff'.mp (ah (@jQ n r d g)).property
  have hP:t*Pᴴ=Pᴴ*s:=DG s t P hs (mul_eq_one_comm.mp ht) (OT r d g)
  have hF:s*Fᴴ=Fᴴ*U:=DG U s F (NC r d g)
    (mul_eq_one_comm.mp hs) (Gx r d g).symm
  have hJ:J*R=U*J:=EN hd g
  change t*(Pᴴ*Fᴴ*J)=(Pᴴ*Fᴴ*J)*R
  calc
    _=(t*Pᴴ)*Fᴴ*J:=by simp only [Zad]
    _=(Pᴴ*s)*Fᴴ*J:=by rw [hP]
    _=Pᴴ*(s*Fᴴ)*J:=by simp only [Zad]
    _=Pᴴ*(Fᴴ*U)*J:=by rw [hF]
    _=Pᴴ*Fᴴ*(U*J):=by simp only [Zad]
    _=Pᴴ*Fᴴ*(J*R):=by rw [← hJ]
    _=_:=by simp only [Zad]
lemma shapeStripSynthesis_conjugates {n r d:ℕ} (hd:d ≤ 2^r) (g:Zae (Fin n)):
    (bd n r d hd)ᴴ*(ah (@jQ n r d g):Op (gC n r d))*
      bd n r d hd=ml d g:=by
  rw [Zad,J4,← Zad,shapeStripSynthesis_isometry,ZaF]
end
section
open Matrix
lemma Ua {n d:ℕ} (r:ℕ) (x:Word n d) (g:Zae (Fin n)):
    fk g (c_ r x)=c_ r (x ∘ g.symm):=by
  apply lu
  intro i
  rw [ud,pO,pO]
  rfl
lemma physicalWordBitsEquiv_action {n r d:ℕ} (hd:d ≤ 2^r) (x:Word n d) (g:Zae (Fin n)):
    jQ g (bs n r d hd x)=bs n r d hd (x ∘ g.symm):=by
  apply ZaC
  exact Ua r x g
lemma J_ {n r d:ℕ} (hd:d ≤ 2^r) (g:Zae (Fin n)):
    Zai (bs n r d hd).symm (bs n r d hd).symm
      (ah (@jQ n r d g):Op (gC n r d))=
      Zcp d n g:=by
  ext x y
  simp only [ZbZ,ZaY,Zfm,eo,
    physicalWordBitsEquiv_action,Zcp,ZdR,
    (bs n r d hd).injective.eq_iff]
end
section
open Matrix
lemma Lf {G L:Type} [Group G] [DecidableEq L]
    (d:L → ℕ) (r:(l:L) → G →* Zab (Fin (d l)) ℂ)
    (A B:L → Type) [∀ l,DecidableEq (A l)] [∀ l,DecidableEq (B l)]
    (E:(l:L) → A l ≃ B l) (g:G):
    Zai (kA d A B E) (kA d A B E)
      (eD d r A g)=eD d r B g:=by
  ext ⟨l,i,a⟩ ⟨k,j,b⟩
  simp only [ZbZ,ZaY,IX]
  by_cases hl:l=k
  · subst k
    simp only [eD,ZcK,Zam,
      ZbL,Zbc,(E l).symm.injective.eq_iff]
  · simp only [eD,Zdt _ _ _ hl]
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
lemma Jd {G L a b:Type} [Group G] [Fintype L] [DecidableEq L]
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (mA mB dim:L → ℕ)
    (rA:G →* Zab a ℂ) (rB:G →* Zab b ℂ)
    (rho:∀ l,G →* Zab (Fin (dim l)) ℂ)
    (adf:∀ l,Irreducible (rho l))
    (ac5:∀ l l',l ≠ l' → Inequivalent (rho l) (rho l'))
    (TA:Matrix (RepIndex mA dim) a ℂ) (TB:Matrix (RepIndex mB dim) b ℂ)
    (hLA:TA * TAᴴ=1) (hRA:TAᴴ * TA=1)
    (hLB:TB * TBᴴ=1) (hRB:TBᴴ * TB=1)
    (hIA:∀ g,TA * (rA g:Op a) * TAᴴ=Zbq
      (fun l=> Zam (1:Op (Fin (mA l))) (rho l g:Op (Fin (dim l)))))
    (hIB:∀ g,TB * (rB g:Op b) * TBᴴ=Zbq
      (fun l=> Zam (1:Op (Fin (mB l))) (rho l g:Op (Fin (dim l)))))
    (M:Matrix b a ℂ) (hM:∀ g,(M * (rA g:Op a):Matrix b a ℂ)=(rB g:Op b) * M):
    ∃ B:∀ l,Matrix (Fin (mB l)) (Fin (mA l)) ℂ,
      TB * M * TAᴴ=Zbq (fun l=> Zam (B l) (1:Op (Fin (dim l)))):=by
  let eA:=Zaf a
  let eB:=Zaf b
  let rA':=(py eA).comp rA
  let rB':=(py eB).comp rB
  let DA:=uq mA dim rA rho TA hLA hRA hIA
  let DB:=uq mB dim rB rho TB hLB hRB hIB
  let M':=Zai eB eA M
  have hM' (g:G):(M' * (rA' g:Op (Fin (Zaa a))):
      Matrix (Fin (Zaa b)) (Fin (Zaa a)) ℂ)=(rB' g:Op (Fin (Zaa b))) * M':=by
    change Zai eB eA M * Zai eA eA (rA g:Op a)=
      Zai eB eB (rB g:Op b) * Zai eB eA M
    rw [el,el,hM g]
  obtain ⟨B,hB⟩:=lemma_B_2 (Zaa a) (Zaa b) mA mB dim rA' rB' rho adf ac5 DA DB M' hM'
  refine ⟨B,?_⟩
  have hh:DB.T * M' * DA.Tᴴ=TB * M * TAᴴ:=by
    change Zai (ZaB _) eB TB * Zai eB eA M *
      (Zai (ZaB _) eA TA)ᴴ=_
    rw [ZbK,el,el]
    rfl
  rw [hh] at hB
  exact hB
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
lemma OO {L:Type} [DecidableEq L] {a b c d:L → Type}
    (A:∀ l,Matrix (a l) (c l) ℂ) (B:∀ l,Matrix (b l) (d l) ℂ):
    Zai (vO a b) (vO c d)
      (Zbq (fun l=> Zam (A l) (B l)))=
      Zbq (fun l=> Zam (B l) (A l)):=by
  ext ⟨l,x,y⟩ ⟨m,u,v⟩
  by_cases hlm:l=m
  · subst m
    simp [ZbZ,vO,Zej,Zam,mul_comm]
  · simp [ZbZ,vO,Zej,hlm]
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
lemma schurTransform_of_permutation_coordinates_with_matrix {n d:ℕ} (hn:0 < n)
    (κ:SpechtModel n) (U:Matrix (SchurIndex n d) (Word n d) ℂ)
    (hL:U*Uᴴ=1) (hR:Uᴴ*U=1)
    (hP:∀ g,U * Zcp d n g * Uᴴ=
      Zbq (fun lam:Shape n=> Zam
        (κ.action lam g:Op (Fin (spechtDim lam))) (1:Op (Fin (weylDim d lam))))):
    (∃ S:SchurTransform κ d,S.U=U):=by
  obtain ⟨adf,ac5⟩:=spechtModel_properties n hn κ
  let T:Matrix (RepIndex (fun lam:Shape n=> weylDim d lam) (fun lam:Shape n=> spechtDim lam))
      (Word n d) ℂ:=Zai (o6 n d) (ZaB _) U
  have hTL:T*Tᴴ=1:=by
    change Zai (o6 n d) (ZaB _) U *
      (Zai (o6 n d) (ZaB _) U)ᴴ=1
    rw [ZbK,el,hL,q1]
  have hTR:Tᴴ*T=1:=by
    change (Zai (o6 n d) (ZaB _) U)ᴴ *
      Zai (o6 n d) (ZaB _) U=1
    rw [ZbK,el,hR,q1]
  have hTI (g:Zae (Fin n)):T * (rM n d g:Op (Word n d)) * Tᴴ=
      Zbq (fun lam:Shape n=> Zam
        (1:Op (Fin (weylDim d lam))) (κ.action lam g:Op (Fin (spechtDim lam)))):=by
    change Zai (o6 n d) (ZaB _) U *
      Zai (ZaB _) (ZaB _) (Zcp d n g) *
      (Zai (o6 n d) (ZaB _) U)ᴴ=_
    rw [ZbK,el,el,hP]
    exact OO (fun lam:Shape n=> (κ.action lam g:Op (Fin (spechtDim lam))))
      (fun lam:Shape n=> (1:Op (Fin (weylDim d lam))))
  have hA (A:Op (Fin d)):∃ B:∀ lam:Shape n,Op (Fin (weylDim d lam)),
      U * tensor n A * Uᴴ=Zbq (fun lam=>
        Zam (1:Op (Fin (spechtDim lam))) (B lam)):=by
    obtain ⟨B,hB⟩:=Jd
      (fun lam:Shape n=> weylDim d lam) (fun lam:Shape n=> weylDim d lam) (fun lam:Shape n=> spechtDim lam)
      (rM n d) (rM n d) κ.action adf ac5
      T T hTL hTR hTL hTR hTI hTI (tensor n A) (fun g=> tensor_perm_natural n d d A g)
    refine ⟨B,?_⟩
    apply (Zai (o6 n d) (o6 n d)).injective
    change Zai (o6 n d) (ZaB _) U *
      Zai (ZaB _) (ZaB _) (tensor n A) *
      (Zai (o6 n d) (ZaB _) U)ᴴ=_ at hB
    rw [ZbK,el,el] at hB
    rw [hB]
    exact (OO (fun lam:Shape n=> (1:Op (Fin (spechtDim lam)))) B).symm
  choose B hB using hA
  refine ⟨{ U:=U
            left_unitary:=hL
            right_unitary:=hR
            nu:=fun lam A=> B A lam
            intertwines:=?_ },rfl⟩
  intro g A
  calc
    _=(U * Zcp d n g * Uᴴ) * (U * tensor n A * Uᴴ):=by
      symm
      calc
        _=U * Zcp d n g * (Uᴴ*U) * tensor n A * Uᴴ:=by
          simp only [Zad]
        _=_:=by rw [hR];simp only [ZaO,Zad]
    _=_:=by
      rw [hP,hB,← ZeP]
      congr 1
      funext lam
      simp only [Zam,← Zds,ZaO,ZaF]
end
section
open Matrix
open scoped ComplexConjugate
lemma Gu (n r d:ℕ) (hfit:d ≤ 2^r):
    b7 n r d hfit*(b7 n r d hfit)ᴴ=1:=by
  unfold b7
  rw [ZbK,Zce,el,
    shapeStripSynthesis_isometry,q1]
lemma Fw {n r d:ℕ} (hn:0 < n) (hd:1 ≤ d) (hfit:d ≤ 2^r):
    (b7 n r d hfit)ᴴ*b7 n r d hfit=1:=by
  unfold b7
  rw [ZbK,Zce,el,
    shapeStripSynthesis_coisometry hn hd hfit (p5 n),q1]
lemma Hu {n r d:ℕ} (hfit:d ≤ 2^r) (g:Zae (Fin n)):
    b7 n r d hfit*Zcp d n g*(b7 n r d hfit)ᴴ=
      Zbq (fun lam:Shape n=> Zam
        (aX lam g:Op (Fin (spechtDim lam))) (1:Op (Fin (weylDim d lam)))):=by
  rw [← J_ hfit g]
  unfold b7
  rw [ZbK,Zce,el,el,
    shapeStripSynthesis_conjugates]
  exact Lf (@spechtDim n) (fun l=> aX l)
    (fun l=> aB l.val d) (fun l=> Fin (weylDim d l))
    (fun l=> eR l) g
lemma Ah {n r d:ℕ} (hn:0 < n) (hd:1 ≤ d) (hfit:d ≤ 2^r):
    ∃ S:SchurTransform (p5 n) d,S.U=b7 n r d hfit:=
  schurTransform_of_permutation_coordinates_with_matrix hn (p5 n) _
    (Gu n r d hfit) (Fw hn hd hfit)
    (Hu hfit)
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
end
section
open Matrix
open scoped ComplexConjugate ENNReal
end
section
open Matrix
open scoped ComplexConjugate ENNReal
end
section
end
section
open Matrix
open scoped ComplexConjugate
open BooleanPrograms
end
section
end
section
open Matrix
open scoped ComplexConjugate ENNReal
end
section
open Matrix
end
section
end
section
end
section
end
section
end
section
end
section
open Matrix
open scoped Matrix ComplexConjugate
end
section
open Matrix
open BooleanPrograms
end
section
open Matrix
open scoped ComplexConjugate
end
section
open Matrix
open scoped ComplexConjugate ENNReal
end
end RandomDimReduction.Channel
section
open Matrix MeasureTheory RandomDimReduction.Channel
open scoped ComplexConjugate ENNReal
attribute [local instance] Classical.propDecidable Classical.decEq
end
end

set_option autoImplicit false
noncomputable section
open Matrix RandomDimReduction.Channel
open scoped ComplexConjugate
attribute [local instance] Classical.propDecidable Classical.decEq
theorem solution {n r d : ℕ}
    (hn : 0 < n) (hd : 1 ≤ d) (hfit : d ≤ 2^r) :
    (∃ S : SchurTransform (youngSpechtModel n) d,
      S.U = shapeStripSchurMatrix n r d hfit) ∧
    (∀ hq : n ≤ 2^(qubits n+1),
      (wordCosetSchurUnitary n r hn : Op (Bits (wordCosetWidth n r (qubits n+1)))) *
        inclusionMatrix (boundedCosetRawEmbedding n r d (qubits n+1)) =
      inclusionMatrix (boundedCosetFourierEmbedding n r d (qubits n+1) hq) *
        shapeStripFourierColumns n r d hfit * (shapeStripSynthesis n r d hfit)ᴴ) := by
  exact ⟨RandomDimReduction.Channel.Ah hn hd hfit, fun hq => RandomDimReduction.Channel.Be hn hd hfit hq⟩
