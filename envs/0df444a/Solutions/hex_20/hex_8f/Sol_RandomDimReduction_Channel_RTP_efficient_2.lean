-- Prove2me | solution 2 for RandomDimReduction.Channel.RTP_efficient
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:46:16.676128+00:00
-- url     : https://prove2.me/submissions/a140e08c-a49f-47ae-825e-8d20517b7bcd

import Theorems.hex_33.hex_c8.Thm_RandomDimReduction_Channel_concreteSchur_correctness
import Theorems.hex_97.hex_7f.Thm_RandomDimReduction_Channel_clean_implementationJointCircuit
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
lemma Yw {a b:ℕ} (C:Circuit a b) (x:Bits C.wires):
    dZ C x=(fun i=> x (C.output i),fun t=> x t.val):=rfl
end
section
set_option maxHeartbeats 400000
open Matrix
open scoped Matrix ComplexConjugate
end
section
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
end
section
end
section
open Matrix
open scoped ComplexConjugate
open BooleanPrograms GTAlternating.Bases
lemma G9 {n r d q:ℕ} (hq:n ≤ 2^q)
    (beta:bJ n r d) (l:Shape n) (Q R:Fin (spechtDim l)):
    b_ n r d q hq (beta,⟨l,Q,R⟩)=
      ga beta.val.val (bg l Q) (bg l R):=rfl
end
section
lemma MJ {W:Type} {n:ℕ} (e:W ≃ Fin n) (x:Bits n) (w:W):
    (aI e).symm x w=x (e w):=rfl
end
section
open Matrix
open scoped ComplexConjugate
lemma O1 {n d r:ℕ} (hfit:d ≤ 2^r) (w:Word n d):
    bD (n:=n) r hfit w=c_ r w:=rfl
end
section
open Matrix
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
lemma TN (xs:List Bool) (gs:List BoolGate):
    (values xs gs).length=xs.length + gs.length:=by
  induction gs generalizing xs with
  | nil=> simp [values]
  | cons g gs ih=> simpa [values,ZcL,Zdd,Nat.add_left_comm,ZcM] using ih (xs ++ [g.value xs])
lemma XV (xs:List Bool) (gs:List BoolGate) {i:ℕ} (hi:i < xs.length):
    (values xs gs).getD i false=xs.getD i false:=by
  induction gs generalizing xs with
  | nil=> rfl
  | cons g gs ih=>
    change (values (xs ++ [g.value xs]) gs).getD i false=_
    rw [ih (xs ++ [g.value xs]) (by simp only [ZbP,ZfJ]; omega)]
    exact List.getD_append xs _ false i hi
lemma Zz {N:ℕ} {gs hs:List BoolGate}
    (hg:wC N gs) (hh:wC (N + gs.length) hs):wC N (gs ++ hs):=by
  intro k
  by_cases h:k.val < gs.length
  · simpa [ZfK,List.getElem_append_left h] using hg ⟨k,h⟩
  · have hk:k.val - gs.length < hs.length:=by simpa using (show k.val - gs.length < hs.length by have:=k.isLt; simp only [ZbP] at this; omega)
    simpa [ZfK,List.getElem_append_right (ZdN h),
      show N + gs.length + (k.val - gs.length)=N + k.val by omega] using hh ⟨k.val - gs.length,hk⟩
lemma aaf {ι κ:Type} (p:Program ι κ) (N:ℕ) (env:ι → ℕ)
    (he:∀ i,env i < N):
    let z:=p.compile N env
    z.1.length=p.cost ∧ wC N z.1 ∧ (∀ i,z.2 i < N + z.1.length) ∧
    ∀ xs:List Bool,xs.length=N → ∀ i,
      (values xs z.1).getD (z.2 i) false=p.value (fun j=> xs.getD (env j) false) i:=by
  induction p generalizing N with
  | wire f=> simp [Program.compile,Program.cost,wC,values,Program.value,he]
  | gate op a b=>
    refine ⟨rfl,?_,?_,?_⟩
    · change wC N [⟨op,env a,env b⟩]
      intro k
      have hk:k.val=0:=by have h:=k.isLt; change k.val < 1 at h; omega
      simpa [ZfK,hk] using And.intro (he a) (Or.inr (he b):op=BoolOp.not ∨ env b < N)
    · intro i; simp [Program.compile]
    · intro xs hx i
      simp [Program.compile,values,Program.value,BoolGate.value,um,hx,
        List.getD_eq_getElem?_getD]
      cases op <;> simp
  | @pair ι κ τ p q ihp ihq=>
    obtain ⟨hp,hgp,hop,hvp⟩:=ihp N env he
    obtain ⟨hq,hgq,hoq,hvq⟩:=ihq (N + (p.compile N env).1.length) env (fun i=> by have:=he i; omega)
    refine ⟨by simp only [Program.compile,Program.cost,ZbP]; rw [hq,hp],Zz hgp hgq,?_,?_⟩
    · intro i; cases i with
      | inl i=> simpa [Program.compile,Zdd] using (Nat.lt_add_right (q.compile (N + (p.compile N env).1.length) env).1.length (hop i))
      | inr i=> simpa [Program.compile,Zdd] using hoq i
    · intro xs hx i
      cases i with
      | inl i=>
        change (values xs ((p.compile N env).1 ++ (q.compile (N + (p.compile N env).1.length) env).1)).getD _ false=_
        simp only [values,Zde]
        change (values (values xs (p.compile N env).1) _).getD _ false=_
        rw [XV _ _ (by rw [TN,hx]; exact hop i)]
        exact hvp xs hx i
      | inr i=>
        change (values xs ((p.compile N env).1 ++ (q.compile (N + (p.compile N env).1.length) env).1)).getD _ false=_
        simp only [values,Zde]
        change (values (values xs (p.compile N env).1) _).getD _ false=_
        simp only [Program.compile,Program.value,ZaP]
        rw [hvq _ (by rw [TN,hx])]
        congr 1
        funext j; exact XV xs _ (hx ▸ he j)
  | @comp ι κ τ p q ihp ihq=>
    obtain ⟨hp,hgp,hop,hvp⟩:=ihp N env he
    obtain ⟨hq,hgq,hoq,hvq⟩:=ihq (N + (p.compile N env).1.length) (p.compile N env).2 hop
    refine ⟨by simp only [Program.compile,Program.cost,ZbP]; rw [hq,hp],Zz hgp hgq,
      by simpa [Program.compile,Zdd] using hoq,?_⟩
    intro xs hx i
    change (values xs ((p.compile N env).1 ++ (q.compile (N + (p.compile N env).1.length) (p.compile N env).2).1)).getD _ false=_
    simp only [values,Zde]
    change (values (values xs (p.compile N env).1) _).getD _ false=_
    simp only [Program.compile,Program.value]
    rw [hvq _ (by rw [TN,hx])]
    congr 1
    funext j; exact hvp xs hx j
lemma hp_wire {ι κ:Type} (f:κ → ι):aj (fun x=> x ∘ f) 0:=
  ⟨.wire f,rfl,le_rfl⟩
lemma OZ {N M s:ℕ} {f:(Fin N → Bool) → Fin M → Bool}
    (hf:aj f s):
    ∃ G:BoolCircuit N M,G.WellFormed ∧ G.size ≤ s ∧ G.eval=f:=by
  obtain ⟨p,hp,hc⟩:=hf
  let z:=p.compile N ZaV
  obtain ⟨hz,hg,ho,hv⟩:=aaf p N ZaV (fun i=> i.isLt)
  refine ⟨⟨z.1,z.2⟩,⟨hg,ho⟩,?_,?_⟩
  · change z.1.length ≤ s; exact hz.trans_le hc
  · funext x j
    change (values (ZbF x) z.1).getD (z.2 j) false=f x j
    rw [hv _ (by simp)]
    have hx:(fun i:Fin N=> (ZbF x).getD i.val false)=x:=by
      funext i; simp [i.isLt]
    rw [hx,hp]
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
end BooleanPrograms
end
section
namespace BooleanPrograms
attribute [-simp] bool_false bool_true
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
open QAlgorithms
open scoped BigOperators
namespace BooleanPrograms
attribute [-simp] bool_false bool_true
end BooleanPrograms
end
section
open Matrix
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise
lemma YO {a b:ℕ} (C:Circuit a b) (x y:Bits C.wires) (z z':Bits b):
    ((∀ i,x (C.output i)=z i) ∧ (∀ i,y (C.output i)=z' i) ∧
      (∀ t,(∀ i,C.output i ≠ t) → x t=y t)) ↔
    ((dZ C x).1=z ∧ (dZ C y).1=z' ∧
      (dZ C x).2=(dZ C y).2):=by
  simp only [Yw,ZaU,Zbb,funext_iff,Subtype.forall]
lemma xl {a b:ℕ} (C:Circuit a b) (Y:Op (Bits C.wires)) (z z':Bits b):
    discard C Y z z'=∑ e:Environment C → Bool,
      Y ((dZ C).symm (z,e)) ((dZ C).symm (z',e)):=by
  let E:=dZ C
  let F:=fun x y:Bits C.wires=>
    if (E x).1=z ∧ (E y).1=z' ∧ (E x).2=(E y).2 then Y x y else 0
  have he:discard C Y z z'=∑ x,∑ y,F x y:=by
    unfold discard
    apply Zaj rfl
    intro x _
    apply Zaj rfl
    intro y _
    simp only [F,E,YO]
  rw [he]
  have he':(∑ x,∑ y,F x y)=∑ p:Bits b × (Environment C → Bool),
      ∑ q:Bits b × (Environment C → Bool),F (E.symm p) (E.symm q):=by
    calc
      _=∑ p:Bits b × (Environment C → Bool),∑ y,F (E.symm p) y:=
        (E.symm.sum_comp (fun x=> ∑ y,F x y)).symm
      _=_:=by
        apply Zaj rfl
        intro p _
        exact (E.symm.sum_comp (fun y=> F (E.symm p) y)).symm
  rw [he']
  simp [F,E.apply_symm_apply,Zbx,ite_and]
  rfl
lemma Ym {a b:ℕ} (C:Circuit a b) (Y:Op (Bits C.wires)):
    (discard C Y).trace=Y.trace:=by
  simp only [ZdA,Matrix.diag,xl]
  calc
    _=∑ p:Bits b × (Environment C → Bool),Y ((dZ C).symm p) ((dZ C).symm p):=
      (Zbx _).symm
    _=_:=(dZ C).symm.sum_comp (fun x:Bits C.wires=> Y x x)
lemma HI {a b:ℕ} (C:Circuit a b):Zcd (dN C):=by
  intro x y h
  funext i
  have he:=congrFun h (⟨i.val,lt_of_lt_of_le i.isLt C.input_fits⟩:Fin C.wires)
  simpa only [dN,dif_pos i.isLt] using he
lemma xU {a b:ℕ} (C:Circuit a b) (x:Bits C.wires) (y:Bits a):
    inputEmbedding C x y=if x=dN C y then 1 else 0:=by
  have he:((∀ i:Fin a,x ⟨i.val,lt_of_lt_of_le i.isLt C.input_fits⟩=y i) ∧
      (∀ i:Fin C.wires,a ≤ i.val → x i=false)) ↔ x=dN C y:=by
    constructor
    · intro h
      funext t
      by_cases ht:t.val < a
      · simpa only [dN,dif_pos ht] using h.1 ⟨t.val,ht⟩
      · simpa only [dN,dif_neg ht] using h.2 t (ZdN ht)
    · rintro rfl
      constructor
      · intro i; simp only [dN,dif_pos i.isLt]
      · intro i hi; simp only [dN,dif_neg (Nat.not_lt.mpr hi)]
  simp only [inputEmbedding,he]
lemma inputEmbedding_isometry {a b:ℕ} (C:Circuit a b):
    (inputEmbedding C)ᴴ * inputEmbedding C=1:=by
  ext x y
  simp [xU,Zav,ZaH,Zbc,
    (HI C).eq_iff,eq_comm]
lemma Sh {a b:ℕ} (C:Circuit a b):
    (circuitUnitary C * inputEmbedding C)ᴴ * (circuitUnitary C * inputEmbedding C)=1:=by
  have hU:=(uu C).1
  simp only [Zcv] at hU
  simp only [ZaN,Zad]
  rw [← Zad (circuitUnitary C)ᴴ (circuitUnitary C),hU,ZaF,
    inputEmbedding_isometry]
lemma Xd {a b:ℕ} (C:Circuit a b) (X:Op (Bits a)):
    (circuitChannel C X).trace=X.trace:=by
  unfold circuitChannel
  rw [Ym,Zdg,Sh,ZaF]
end
section
open Matrix
open scoped Matrix ComplexConjugate MatrixOrder ComplexOrder InnerProductSpace
lemma Zd {n:Type} [Fintype n] [DecidableEq n] (Y:Matrix n n ℂ):
    (cfc Zac Y).PosSemidef:=by
  rw [← Matrix.nonneg_iff_posSemidef]
  exact cfc_nonneg (fun t _=> ZbE t)
lemma YW {n:Type} [Fintype n] [DecidableEq n] (X:Matrix n n ℂ):
    cfc Zac (Xᴴ * X) * cfc Zac (Xᴴ * X)=Xᴴ * X:=by
  have hnn:(0:Matrix n n ℂ) ≤ Xᴴ * X:=
    Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_conjTranspose_mul_self X)
  rw [← cfc_mul Zac Zac (Xᴴ * X)]
  conv_rhs=> rw [← cfc_id ℝ (Xᴴ * X)]
  apply cfc_congr
  intro t ht
  exact ZeS (spectrum_nonneg_of_nonneg hnn ht)
lemma yb {n:Type} [Fintype n] [DecidableEq n] (X:Matrix n n ℂ):
    ∃ W:Matrix n n ℂ,Wᴴ * W=1 ∧ X=W * cfc Zac (Xᴴ * X):=by
  set P:=cfc Zac (Xᴴ * X) with aej
  have hP:P.PosSemidef:=Zd _
  have hPP:P * P=Xᴴ * X:=YW X
  let a:EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ n:=Matrix.toEuclideanLin P
  let b:EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ n:=Matrix.toEuclideanLin X
  have hinner:∀ v,⟪a v,a v⟫_ℂ=⟪b v,b v⟫_ℂ:=by
    intro v
    simp only [a,b,ZfO,EuclideanSpace.inner_toLp_toLp]
    rw [dotProduct_comm,dotProduct_comm (X *ᵥ _)]
    rw [ZeT,ZeT,← ZeU,← ZeU,
      Zap,Zap,hP.1.eq,hPP]
  have hnorm:∀ v,‖a v‖=‖b v‖:=by
    intro v
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),@norm_sq_eq_re_inner ℂ,@norm_sq_eq_re_inner ℂ,
      hinner]
  have ad3:LinearMap.ker a ≤ LinearMap.ker b:=by
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    rw [← norm_eq_zero,← hnorm,hv,norm_zero]
  let L0:LinearMap.range a →ₗ[ℂ] EuclideanSpace ℂ n:=
    (LinearMap.ker a).liftQ b ad3 ∘ₗ a.quotKerEquivRange.symm.toLinearMap
  have hL0:∀ v,L0 ⟨a v,LinearMap.mem_range_self a v⟩=b v:=by
    intro v
    simp only [L0,LinearMap.coe_comp,Zbe,LinearEquiv.coe_coe,
      LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  let L:LinearMap.range a →ₗᵢ[ℂ] EuclideanSpace ℂ n:=
    { toLinearMap:=L0
      norm_map':=by
        rintro ⟨s,v,rfl⟩
        rw [hL0,← hnorm]
        rfl }
  let E:=L.extend
  have hE:∀ v,E (a v)=b v:=by
    intro v
    have:=L.extend_apply ⟨a v,LinearMap.mem_range_self a v⟩
    rw [this]
    exact hL0 v
  let W:Matrix n n ℂ:=fun i j=> (E (Zdh j 1)) i
  have hWv:∀ v:EuclideanSpace ℂ n,W *ᵥ (WithLp.ofLp v)=WithLp.ofLp (E v):=by
    intro v
    have hv:v=∑ j,v j • Zdh j (1:ℂ):=by
      ext i; simp [ZfP,Pi.single_apply]
    conv_rhs=> rw [hv]
    ext i
    simp [ZbH,dotProduct,W,map_sum,map_smul,mul_comm]
  refine ⟨W,?_,?_⟩
  · ext i j
    have:=E.inner_map_map (Zdh i 1) (Zdh j 1)
    rw [Zgj,Zgj] at this
    simp only [Zav,ZaH,Zbc]
    rw [dotProduct] at this
    simp only [Pi.star_apply] at this
    rw [show (∑ k,star (W k i) * W k j)=∑ k,(E (Zdh j 1)) k *
      star ((E (Zdh i 1)) k) from Zaj rfl (fun k _=> mul_comm _ _)]
    rw [this]
    simp [dotProduct,Pi.single_apply,eq_comm]
  · ext i j
    have h1:=congrFun (hWv (WithLp.toLp 2 (fun k=> P k j))) i
    have h2:=hE (Zdh j 1)
    have h3:a (Zdh j 1)=WithLp.toLp 2 (fun k=> P k j):=by
      ext k; simp [a,ZfO,ZbH,dotProduct,ZfP]
    rw [h3] at h2
    rw [h2] at h1
    simp only [Zav]
    simp only [ZbH,dotProduct] at h1
    rw [h1]
    simp [b,ZfO,ZbH,dotProduct,ZfP]
lemma Nl {ι:Type} [Fintype ι] [DecidableEq ι]
    {U:Op ι} (hU:Uᴴ * U=1) (i:ι):‖U i i‖ ≤ 1:=by
  have hs (z:ℂ):(star z * z).re=‖z‖ ^ 2:=by
    rw [Zcs,← ZfQ,Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  have he:=congrArg (fun A:Op ι=> (A i i).re) hU
  simp only [Zav,ZaH,Zev,Complex.one_re,
    ZeV] at he
  have hi:‖U i i‖ ^ 2 ≤ 1:=by
    calc
      _=(star (U i i) * U i i).re:=(hs _).symm
      _ ≤ ∑ j,(star (U j i) * U j i).re:=by
        exact ZeW (s:=ZbI) (f:=fun j=> (star (U j i) * U j i).re)
          (fun j _=> by rw [hs];positivity) (Zat i)
      _=1:=he
  nlinarith [norm_nonneg (U i i)]
lemma TO {ι:Type} [Fintype ι] [DecidableEq ι]
    {U P:Op ι} (hU:Uᴴ * U=1) (hP:P.PosSemidef):
    ‖(U * P).trace‖ ≤ P.trace.re:=by
  let Q:=(hP.1.eigenvectorUnitary:Op ι)
  have hQ:Qᴴ * Q=1:=Unitary.coe_star_mul_self hP.1.eigenvectorUnitary
  have hQ':Q * Qᴴ=1:=mul_eq_one_comm.mp hQ
  have hV:(Qᴴ * U * Q)ᴴ * (Qᴴ * U * Q)=1:=by
    simp only [ZaN,Zce,Zad]
    calc
      _=Qᴴ * Uᴴ * (Q * Qᴴ) * U * Q:=by simp only [Zad]
      _=Qᴴ * (Uᴴ * U) * Q:=by rw [hQ'];simp only [ZaO,Zad]
      _=1:=by rw [hU,ZaO,hQ]
  have abn:P=Q * ZeX (fun i=> (hP.1.eigenvalues i:ℂ)) * Qᴴ:=by
    exact hP.1.spectral_theorem
  have ht:(U * P).trace=∑ i,(Qᴴ * U * Q) i i * (hP.1.eigenvalues i:ℂ):=by
    calc
      _=(U * Q * ZeX (fun i=> (hP.1.eigenvalues i:ℂ)) * Qᴴ).trace:=by
        conv_lhs=> rw [abn]
        simp only [Zad]
      _=((Qᴴ * U * Q) * ZeX (fun i=> (hP.1.eigenvalues i:ℂ))).trace:=by
        rw [Zdg];simp only [Zad]
      _=_:=by simp only [ZdA,Matrix.mul_diagonal,Matrix.diag]
  rw [ht]
  calc
    _ ≤ ∑ i,‖(Qᴴ * U * Q) i i * (hP.1.eigenvalues i:ℂ)‖:=norm_sum_le _ _
    _ ≤ ∑ i,hP.1.eigenvalues i:=by
      apply ZbV
      intro i _
      rw [norm_mul,Zew,ZcD,abs_of_nonneg (hP.eigenvalues_nonneg i)]
      simpa using mul_le_mul_of_nonneg_right (Nl hV i)
        (hP.eigenvalues_nonneg i)
    _=P.trace.re:=by rw [hP.1.trace_eq_sum_eigenvalues,ZeV];simp
lemma Fl {ι:Type} [Fintype ι] [DecidableEq ι] (A:Op ι):
    0 ≤ Zau A:=by
  exact (Complex.nonneg_iff.mp (Zd (Aᴴ * A)).trace_nonneg).1
lemma Fp {ι:Type} [Fintype ι] [DecidableEq ι]
    {U:Op ι} (hU:Uᴴ * U=1) (A:Op ι):
    ‖(U * A).trace‖ ≤ Zau A:=by
  obtain ⟨W,hW,hA⟩:=yb A
  have hUW:(U*W)ᴴ * (U*W)=1:=by
    simp only [ZaN,Zad]
    rw [← Zad Uᴴ U,hU,ZaF,hW]
  conv_lhs=> rw [hA,← Zad]
  exact TO hUW (Zd _)
lemma L4 {ι:Type} [Fintype ι] [DecidableEq ι] (A B:Op ι):
    Zau (A+B) ≤ Zau A + Zau B:=by
  obtain ⟨W,hW,hAB⟩:=yb (A+B)
  have he:Wᴴ * (A+B)=cfc Zac ((A+B)ᴴ * (A+B)):=by
    have h:=congrArg (fun Z=> Wᴴ * Z) hAB
    simpa only [← Zad,hW,ZaF] using h
  have hW':(Wᴴ)ᴴ * Wᴴ=1:=by
    rw [Zce];exact mul_eq_one_comm.mp hW
  calc
    _=(Wᴴ * (A+B)).trace.re:=by rw [he];rfl
    _ ≤ ‖(Wᴴ * (A+B)).trace‖:=Complex.re_le_norm _
    _ ≤ ‖(Wᴴ * A).trace‖ + ‖(Wᴴ * B).trace‖:=by rw [Matrix.mul_add,Matrix.trace_add];exact norm_add_le _ _
    _ ≤ _:=add_le_add (Fp hW' A) (Fp hW' B)
lemma X3 {ι:Type} [Fintype ι] (x:ι → ℂ):(ZdP x (star x)).trace=star x ⬝ᵥ x:=by
  simp [ZdA,ZeY,dotProduct,mul_comm]
lemma Mt {ι:Type} [Fintype ι] [DecidableEq ι] (A:Matrix ι ι ℂ):∃ (σ:ι → ℝ) (v u:ι → ι → ℂ),(∀ k,0 ≤ σ k) ∧
    (∀ k,(ZdP (v k) (star (v k))).trace.re=1) ∧
    (∀ k,(ZdP (u k) (star (u k))).trace.re=1) ∧
    A=∑ k,(σ k:ℂ) • ZdP (v k) (star (u k)) ∧
    (cfc Zac (Aᴴ * A)).trace.re=∑ k,σ k:=by
  obtain ⟨W,hW,adW⟩:=yb A
  set Ab:=cfc Zac (Aᴴ * A) with hAb
  have adK:Ab.PosSemidef:=Zd _
  obtain ⟨Q,σ,hQQ,hσ0,abn,htr⟩:∃ (Q:Matrix ι ι ℂ) (σ:ι → ℝ),star Q * Q=1 ∧
      (∀ k,0 ≤ σ k) ∧ Ab=Q * ZeX (fun k=> (σ k:ℂ)) * star Q ∧
      Ab.trace.re=∑ k,σ k:=by
    have hH:=adK.1
    refine ⟨(hH.eigenvectorUnitary:Matrix ι ι ℂ),hH.eigenvalues,
      Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.2,adK.eigenvalues_nonneg,?_,?_⟩
    · have:=hH.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at this
      exact this
    · rw [hH.trace_eq_sum_eigenvalues,ZeV]; simp
  set u:ι → ι → ℂ:=fun k i=> Q i k
  have hu:∀ k,star (u k) ⬝ᵥ u k=1:=by
    intro k
    have:=congrFun (congrFun hQQ k) k
    simp only [Zav,Matrix.star_apply,Zev] at this
    rw [← this]
    simp [dotProduct,u]
  have abS:Ab=∑ k,(σ k:ℂ) • ZdP (u k) (star (u k)):=by
    rw [abn]
    ext i j
    simp [Zav,Matrix.diagonal_apply,ZbJ,ZeY,u,
      Matrix.star_apply]
    refine Zaj rfl fun k _=> ?_
    ring
  refine ⟨σ,fun k=> W *ᵥ u k,u,hσ0,?_,?_,?_,htr⟩
  · intro k
    rw [X3,ZeT,← ZeU,Zap,
      ← Zcv,show star W * W=1 from hW,ZbW,hu]
    simp
  · intro k; rw [X3,hu]; simp
  · rw [adW,abS,ZdB]
    refine Zaj rfl fun k _=> ?_
    rw [ZdC,Matrix.mul_vecMulVec]
lemma BQ {ι:Type} [Fintype ι] (v:ι → ℂ)
    (hv:(ZdP v (star v)).trace.re=1) (i:ι):‖v i‖ ≤ 1:=by
  have hs (z:ℂ):(z * star z).re=‖z‖ ^ 2:=by
    rw [Zcs,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  have ht:∑ j,‖v j‖ ^ 2=1:=by
    simpa only [ZdA,Matrix.diag,ZeY,ZeV,Pi.star_apply,hs] using hv
  have hi:‖v i‖ ^ 2 ≤ 1:=by
    rw [← ht]
    exact ZeW (s:=ZbI) (f:=fun j=> ‖v j‖^2)
      (fun _ _=> sq_nonneg _) (Zat i)
  nlinarith [norm_nonneg (v i)]
lemma VG {ι:Type} [Fintype ι] [DecidableEq ι] (A:Op ι) (i j:ι):
    ‖A i j‖ ≤ Zau A:=by
  obtain ⟨σ,v,u,hσ,hv,hu,hA,htn⟩:=Mt A
  conv_lhs=> rw [hA]
  simp only [ZbJ,Zcf,ZeY,Pi.star_apply,smul_eq_mul]
  calc
    _ ≤ ∑ k,‖(σ k:ℂ) * (v k i * star (u k j))‖:=norm_sum_le _ _
    _ ≤ ∑ k,σ k:=by
      apply ZbV
      intro k _
      rw [norm_mul,norm_mul,norm_star,Zew,ZcD,abs_of_nonneg (hσ k)]
      have hv':=BQ (v k) (hv k) i
      have hu':=BQ (u k) (hu k) j
      have hprod:‖v k i‖ * ‖u k j‖ ≤ 1:=by nlinarith [norm_nonneg (v k i),norm_nonneg (u k j)]
      simpa using mul_le_mul_of_nonneg_left hprod (hσ k)
    _=_:=htn.symm
end
section
open Matrix
open scoped Matrix ComplexConjugate MatrixOrder ComplexOrder Matrix.Norms.Elementwise
lemma NW {a b:Type} [Fintype a] [Fintype b] [DecidableEq a]
    [DecidableEq b] (V:Matrix b a ℂ) (hV:Vᴴ * V=1) (A:Op a) (hA:A.IsHermitian):
    V * cfc Zac A * Vᴴ=cfc Zac (V * A * Vᴴ):=by
  let F:=isometryConjugation V hV
  have hc:Continuous F:=by change Continuous (fun X:Op a=> V*X*Vᴴ);fun_prop
  have hFA:(F A).IsHermitian:=by
    change (V*A*Vᴴ)ᴴ=V*A*Vᴴ
    simp only [ZaN,Zce,hA.eq,Zad]
  have h:=NonUnitalStarAlgHomClass.map_cfcₙ (S:=ℂ) F Zac A
    (by fun_prop) (by simp) hc hA hFA
  simp only [cfcₙ_eq_cfc (hf0:=ZeZ)] at h
  change V * cfc Zac A * Vᴴ=cfc Zac (V * A * Vᴴ) at h
  exact h
lemma Ys {a b:Type} [Fintype a] [Fintype b] [DecidableEq a]
    [DecidableEq b] (e:a ≃ b) (A:Op a):
    Zau (Zai e e A)=Zau A:=by
  let F:=n_ e
  have hc:Continuous F:=by
    change Continuous (fun A:Op a=> Zai e e A)
    fun_prop
  have hA:=Zgk A
  have hFA:(F (Aᴴ*A)).IsHermitian:=by
    change (Zai e e (Aᴴ*A)).IsHermitian
    change (Zai e e (Aᴴ*A))ᴴ=Zai e e (Aᴴ*A)
    rw [ZbK,hA.eq]
  have h:=StarAlgHomClass.map_cfc (S:=ℂ) F Zac (Aᴴ*A)
    (by fun_prop) hc hA hFA
  change Zai e e (cfc Zac (Aᴴ*A))=
    cfc Zac (Zai e e (Aᴴ*A)) at h
  have he:(Zai e e A)ᴴ * Zai e e A=Zai e e (Aᴴ*A):=by
    rw [ZbK,el]
  unfold Zau
  rw [he,← h]
  change (∑ i:b,(cfc Zac (Aᴴ*A)) (e.symm i) (e.symm i)).re=
    (∑ i:a,(cfc Zac (Aᴴ*A)) i i).re
  exact congrArg Complex.re (e.symm.sum_comp (fun i:a=> (cfc Zac (Aᴴ*A)) i i))
lemma XW {a b:Type} [Fintype a] [Fintype b] (e:a ≃ b) (A:Op a):
    (Zai e e A).trace=A.trace:=by
  exact e.symm.sum_comp (fun i:a=> A i i)
lemma traceNorm_positive_TP_contraction {a b:Type} [Fintype a] [Fintype b]
    [DecidableEq a] [DecidableEq b] [Nonempty a] [Nonempty b]
    (T:Op a →ₗ[ℂ] Op b) (hpos:∀ X,X.PosSemidef → (T X).PosSemidef)
    (htp:∀ X,(T X).trace=X.trace) (X:Op a):
    Zau (T X) ≤ Zau X:=by
  let ea:=Zaf a
  let eb:=Zaf b
  let Fa:=Matrix.reindexLinearEquiv ℂ ℂ ea ea
  let Fb:=Matrix.reindexLinearEquiv ℂ ℂ eb eb
  let T':=Fb.toLinearMap.comp (T.comp Fa.symm.toLinearMap)
  have hp:∀ A:Op (Fin (Zaa a)),A.PosSemidef → (T' A).PosSemidef:=by
    intro A hA
    change (Zai eb eb (T (Zai ea.symm ea.symm A))).PosSemidef
    exact (hpos _ (hA.submatrix ea)).submatrix eb.symm
  have ht:∀ A:Op (Fin (Zaa a)),(T' A).trace=A.trace:=by
    intro A
    change (Zai eb eb (T (Zai ea.symm ea.symm A))).trace=A.trace
    rw [XW,htp,XW]
  have h:=(QAlgorithms.Papers.Independent.Frontier30.P28.trace_norm_contraction
    (Zaa a) (Zaa b) Fintype.card_pos Fintype.card_pos T' hp ht).2 (Fa X)
  change Zau (Fb (T (Fa.symm (Fa X)))) ≤ Zau (Fa X) at h
  rw [Fa.symm_apply_apply] at h
  change Zau (Zai eb eb (T X)) ≤
    Zau (Zai ea ea X) at h
  simpa only [Ys] using h
end
section
open Matrix
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise ENNReal
lemma yk {a b:Type} [Fintype a] [Fintype b] (f:Op a → Op b) (B:ℝ≥0∞):
    diamond f ≤ B ↔ ∀ Y:Op (a×a),Zau Y ≤ 1 →
      ZaX (Zau (stabilize f Y)) ≤ B:=by
  simp only [diamond,iSup_le_iff]
lemma aae {a b:Type} [Fintype a] [Fintype b]:
    diamond (fun _:Op a=> (0:Op b))=0:=by
  have hz (Y:Op (a×a)):stabilize (fun _:Op a=> (0:Op b)) Y=0:=rfl
  simp only [diamond,hz]
  simp [Zau]
lemma ZK {a b:Type} [Fintype a] [Fintype b] (f g:Op a → Op b):
    diamond (fun X=> f X + g X) ≤ diamond f + diamond g:=by
  apply (yk _ _).mpr
  intro Y hY
  have he:stabilize (fun X=> f X + g X) Y=stabilize f Y + stabilize g Y:=rfl
  rw [he]
  calc
    _ ≤ ZaX (Zau (stabilize f Y) + Zau (stabilize g Y)):=
      ZcP (L4 _ _)
    _=ZaX (Zau (stabilize f Y)) +
        ZaX (Zau (stabilize g Y)):=
      ENNReal.ofReal_add (Fl _) (Fl _)
    _ ≤ _:=add_le_add ((yk f _).mp le_rfl Y hY)
      ((yk g _).mp le_rfl Y hY)
lemma yi {a b r:Type} [Fintype a] [Fintype b] [Fintype r]
    (T:Op a →ₗ[ℂ] Op b) (htp:∀ X,(T X).trace=X.trace) (Y:Op (r×a)):
    (cZ (r:=r) T Y).trace=Y.trace:=by
  change (∑ i:r×b,T (fun x y=> Y (i.1,x) (i.1,y)) i.2 i.2)=∑ i:r×a,Y i i
  rw [Zbx,Zbx]
  apply Zaj rfl
  intro i _
  exact htp (fun x y=> Y (i,x) (i,y))
lemma xH {a b r:Type} [Fintype a] [Fintype b] [Fintype r]
    (T:Op a →ₗ[ℂ] Op b) (hcp:Zex T)
    (Y:Op (r×a)) (hY:Y.PosSemidef):
    (cZ (r:=r) T Y).PosSemidef:=by
  let e:=Zaf r
  let f:Fin (Zaa r) × a → r × a:=fun p=> (e.symm p.1,p.2)
  let g:r × b → Fin (Zaa r) × b:=fun p=> (e p.1,p.2)
  have h:=hcp (Zaa r) (Y.submatrix f f) (hY.submatrix f)
  have h':=h.submatrix g
  convert h' using 1
  ext i j
  change T (fun x y=> Y (i.1,x) (j.1,y)) i.2 j.2=
    T (fun x y=> Y (e.symm (e i.1),x) (e.symm (e j.1),y)) i.2 j.2
  simp only [e.symm_apply_apply]
lemma C8 {a b c:Type} [Fintype a] [Fintype b] [Fintype c]
    [Nonempty a] [Nonempty b] [Nonempty c]
    (T:Op b →ₗ[ℂ] Op c) (hT:Zbl T) (f:Op a → Op b):
    diamond (fun X=> T (f X)) ≤ diamond f:=by
  apply (yk _ _).mpr
  intro Y hY
  have he:stabilize (fun X=> T (f X)) Y=
      cZ (r:=a) T (stabilize f Y):=rfl
  rw [he]
  calc
    _ ≤ ZaX (Zau (stabilize f Y)):=
      ZcP (traceNorm_positive_TP_contraction
        (cZ (r:=a) T)
        (xH T hT.1)
        (yi T hT.2) _)
    _ ≤ diamond f:=(yk f _).mp le_rfl Y hY
end
section
open Matrix
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise ENNReal
lemma XZ {a b r:Type} [Fintype a] [Fintype r] [DecidableEq r]
    (V:Matrix b a ℂ) (Y:Op (r×a)):
    stabilize (f4 V) Y=
      Zam (1:Op r) V * Y * (Zam (1:Op r) V)ᴴ:=by
  ext i j
  simp only [stabilize,f4,LinearMap.coe_mk,AddHom.coe_mk,
    Zav,ZaH,Zam,ZbL,
    Zbc,Zbx]
  have abm (p:Prop) [Decidable p] (z:ℂ):
      starRingEnd ℂ (if p then z else 0)=if p then starRingEnd ℂ z else 0:=by
    split_ifs <;> simp
  simp [abm,ite_mul,mul_ite,ZaM,Zct,eq_comm]
lemma sandwichLinearMap_CP {a b:Type} [Fintype a] [Fintype b] (V:Matrix b a ℂ):
    Zex (f4 V):=by
  intro r X hX
  change (stabilize (f4 V) X).PosSemidef
  rw [XZ]
  exact hX.mul_mul_conjTranspose_same _
lemma YD {a b e:Type} [Fintype a] [Fintype b] [Fintype e]
    (V:e → Matrix b a ℂ):Zex (rt V):=by
  intro r X hX
  have he:ZdQ (rt V) X=
      ∑ i,ZdQ (f4 (V i)) X:=by
    ext p q
    simp only [ZdQ,rt,ZfR,ZbJ,
      Zcn,ZdR]
  rw [he]
  exact Matrix.posSemidef_sum _ (fun i _=> sandwichLinearMap_CP (V i) r X hX)
end
section
open Matrix
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise ENNReal
lemma Nb {a b:ℕ} (C:Circuit a b) (X:Op (Bits a)):
    circuitChannel C X=∑ e:Environment C → Bool,p9 C e * X * (p9 C e)ᴴ:=by
  ext z z'
  simp only [circuitChannel,xl,p9,ZbJ,
    Zav,ZaH,ZaY,id_eq]
lemma Jt {a b:ℕ} (C:Circuit a b):
    circuitChannel C=rt (p9 C):=by
  funext X
  simp only [Nb,rt,ZfR,f4,
    LinearMap.coe_mk,AddHom.coe_mk]
lemma xN {a b:ℕ} (C:Circuit a b) (X:Op (Bits a)):
    p8 C X=circuitChannel C X:=by
  exact congrFun (Jt C).symm X
lemma yA {a b:ℕ} (C:Circuit a b):
    Zbl (p8 C):=by
  exact ⟨YD (p9 C),fun X=> by rw [xN,Xd]⟩
end
section
open Matrix
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise ENNReal
lemma wN {a b c:ℕ} (C:Circuit a b) (D:Circuit b c):
    circuitSize (b8 C D)=circuitSize C + circuitSize D:=by
  simp only [circuitSize,b8,ZbP,ZcQ]
  omega
lemma Hw {a b c:ℕ} (C:Circuit a b) (D:Circuit b c) (i:Fin b):
    kL C D ⟨i.val,lt_of_lt_of_le i.isLt D.input_fits⟩=lD C D (C.output i):=by
  simp only [kL,Zas,dif_pos i.isLt,lD]
end
section
open Matrix
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise ENNReal
lemma Vn {a b c:ℕ} (C:Circuit a b) (D:Circuit b c):
    circuitUnitary (b8 C D)=
      aP (kL C D) (circuitUnitary D) *
        aP (lD C D) (circuitUnitary C):=by
  change ((C.gates.map (wx (lD C D))) ++
    (D.gates.map (wx (kL C D)))).foldl (fun U g=> gateMatrix g * U) 1=_
  rw [Zde,pU,vG,vG]
  rfl
end
section
open Matrix
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise ENNReal
lemma Sy {ι:Type} [Fintype ι] [DecidableEq ι] (c:ℂ) (A:Op ι):
    Zau (c • A) ≤ ‖c‖ * Zau A:=by
  obtain ⟨W,hW,hA⟩:=yb (c • A)
  have he:Wᴴ * (c • A)=cfc Zac ((c • A)ᴴ * (c • A)):=by
    have h:=congrArg (fun Z=> Wᴴ*Z) hA
    simpa only [← Zad,hW,ZaF] using h
  have hW':(Wᴴ)ᴴ * Wᴴ=1:=by
    rw [Zce];exact mul_eq_one_comm.mp hW
  calc
    _=(Wᴴ * (c • A)).trace.re:=by rw [he];rfl
    _ ≤ ‖(Wᴴ * (c • A)).trace‖:=Complex.re_le_norm _
    _=‖c‖ * ‖(Wᴴ * A).trace‖:=by rw [ZdC,Zfa,norm_smul]
    _ ≤ _:=mul_le_mul_of_nonneg_left (Fp hW' A) (norm_nonneg _)
lemma KE {ι:Type} [Fintype ι] [DecidableEq ι] (c:ℂ) (A:Op ι):
    Zau (c • A)=‖c‖ * Zau A:=by
  by_cases hc:c=0
  · subst c;simp [Zau]
  apply le_antisymm (Sy c A)
  have h:=Sy c⁻¹ (c • A)
  rw [smul_smul,inv_mul_cancel₀ hc,one_smul,norm_inv] at h
  have h':=mul_le_mul_of_nonneg_left h (norm_nonneg c)
  have hc':‖c‖ ≠ 0:=norm_ne_zero_iff.mpr hc
  simpa only [← mul_assoc,mul_inv_cancel₀ hc',one_mul] using h'
lemma zm {ι e:Type} [Fintype ι] [DecidableEq ι]
    (s:Finset e) (A:e → Op ι):
    Zau (∑ i ∈ s,A i) ≤ ∑ i ∈ s,Zau (A i):=by
  classical
  induction s using Zfb with
  | empty=> simp [Zau]
  | @insert i s hi ih=>
    rw [Zey hi,Zey hi]
    exact (L4 _ _).trans (add_le_add le_rfl ih)
lemma F0 {a b:Type} [Fintype a] [Fintype b]
    [DecidableEq a] [DecidableEq b] (V W:Matrix b a ℂ) (hV:Vᴴ*V=1) (hW:Wᴴ*W=1) (A:Op a):
    Zau (V*A*Wᴴ)=Zau A:=by
  have he:(V*A*Wᴴ)ᴴ * (V*A*Wᴴ)=W*(Aᴴ*A)*Wᴴ:=by
    simp only [ZaN,Zce,Zad]
    rw [← Zad Vᴴ V,hV,ZaF]
  unfold Zau
  rw [he,← NW W hW _ (Zgk A),
    Zdg,hW,ZaF]
lemma UF {ι:Type} [Fintype ι] [DecidableEq ι] (i j:ι):
    Zau (ZaZ i j (1:ℂ))=1:=by
  let ei:Unit ↪ ι:=⟨fun _=> i,fun x y _=> ZcR x y⟩
  let ej:Unit ↪ ι:=⟨fun _=> j,fun x y _=> ZcR x y⟩
  have he:ZaZ i j (1:ℂ)=aa ei * (1:Op Unit) * (aa ej)ᴴ:=by
    ext x y
    simp [aa,ei,ej,Zav,ZaH,ZdS,eq_comm]
    split_ifs <;> simp_all
  rw [he,F0 _ _ (a6 ei) (a6 ej)]
  simp [Zau]
lemma Dt {a r:Type} [Fintype a] [Fintype r] [DecidableEq a]
    [DecidableEq r] (i j:r) (A:Op a):
    Zau (Zam (ZaZ i j (1:ℂ)) A)=Zau A:=by
  let ei:a ↪ r×a:=⟨fun x=> (i,x),fun x y h=> congrArg Zbb h⟩
  let ej:a ↪ r×a:=⟨fun x=> (j,x),fun x y h=> congrArg Zbb h⟩
  have he:Zam (ZaZ i j (1:ℂ)) A=
      aa ei * A * (aa ej)ᴴ:=by
    ext x y
    simp [aa,ei,ej,Zav,ZaH,ZdS,
      Zam,ZbL,eq_comm,Prod.ext_iff,ite_and]
    have abm (p:Prop) [Decidable p]:starRingEnd ℂ (if p then 1 else 0)=
        if p then 1 else 0:=by split_ifs <;> simp
    by_cases hi:i=x.1 <;> by_cases hj:j=y.1 <;> simp [hi,hj,abm]
  rw [he,F0 _ _ (a6 ei) (a6 ej)]
end
section
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
end
section
open QAlgorithms Matrix
lemma Sm {w:ℕ} (op:BoolOp) (a b t:Fin w) (ha:a≠t) (hb:b≠t):
    (j_ op a b t ha hb).length ≤ 3:=by cases op <;> simp [j_]
lemma TI {w:ℕ} (op:BoolOp) (a b t:Fin w) (ha:a≠t) (hb:b≠t)
    (x:Bits w):
    ar (j_ op a b t ha hb) x=
      Zag x t (ZaG (BooleanPrograms.opValue op (x a) (x b)) (x t)):=by
  funext i
  by_cases hi:i=t
  · subst i
    cases op <;>
      simp only [j_,ar,ZcL,Zez,
        Zbi,ZdU,bX,mH,iJ,o3,
        ZaQ,Zag,ha,hb,
        BooleanPrograms.opValue]
    all_goals cases x a <;> cases x b <;> cases x t <;> rfl
  · cases op <;>
      simp [j_,ar,bX,mH,
        iJ,o3,Zag,hi]
lemma UU {w:ℕ} (op:eH w):
    (bX op).symm=bX op:=by cases op <;> rfl
lemma x5 {w:ℕ} (ops:List (eH w)):
    ar ops.reverse=(ar ops).symm:=by
  induction ops with
  | nil=> rfl
  | cons op ops ih=>
    rw [List.reverse_cons,cQ,ih]
    change (ar ops).symm.trans (bX op)=_
    have hc:ar (op::ops)=
        (bX op).trans (ar ops):=by
      have h:=cQ [op] ops
      exact h
    rw [hc,Equiv.symm_trans,UU]
lemma FT {w:ℕ} (ops:List (eH w)) (x:Bits w):
    ar ops.reverse (ar ops x)=x:=by
  rw [x5,Zah]
lemma NH {w q:ℕ} (op:eH w) (h:fL q op)
    (x:Bits w) (i:Fin w) (hi:q ≤ i.val):bX op x i=x i:=by
  cases op with
  | bitNot t=>
    have ht:i≠t:=by intro he;subst i;exact (not_lt_of_ge hi) h
    simp [bX,mH,Zag,ht]
  | bitXor a t hat=>
    have ht:i≠t:=by intro he;subst i;exact (not_lt_of_ge hi) h.2
    simp [bX,iJ,Zag,ht]
  | bitAndXor a b t hat hbt=>
    have ht:i≠t:=by intro he;subst i;exact (not_lt_of_ge hi) h.2.2
    simp [bX,o3,Zag,ht]
lemma SQ {w q:ℕ} (op:eH w) (h:fL q op)
    (x y:Bits w) (hxy:∀ i:Fin w,i.val < q → x i=y i)
    (i:Fin w) (hi:i.val < q):bX op x i=bX op y i:=by
  cases op with
  | bitNot t=>
    have ht:=hxy t h
    simp [bX,mH,Zag,ht,hxy i hi]
  | bitXor a t hat=>
    have ha:=hxy a h.1
    have ht:=hxy t h.2
    simp [bX,iJ,Zag,ha,ht,hxy i hi]
  | bitAndXor a b t hat hbt=>
    have ha:=hxy a h.1
    have hb:=hxy b h.2.1
    have ht:=hxy t h.2.2
    simp [bX,o3,Zag,ha,hb,ht,hxy i hi]
lemma zs {w q:ℕ} (ops:List (eH w))
    (h:∀ op ∈ ops,fL q op) (x:Bits w) (i:Fin w) (hi:q ≤ i.val):
    ar ops x i=x i:=by
  induction ops generalizing x with
  | nil=> rfl
  | cons op ops ih=>
    rw [e7,Zbi,
      ih (fun g hg=> h g (ZfS _ hg)),NH op (h op (by simp)) x i hi]
lemma Bo {w q:ℕ} (ops:List (eH w))
    (h:∀ op ∈ ops,fL q op) (x y:Bits w)
    (hxy:∀ i:Fin w,i.val < q → x i=y i) (i:Fin w) (hi:i.val < q):
    ar ops x i=ar ops y i:=by
  induction ops generalizing x y with
  | nil=> exact hxy i hi
  | cons op ops ih=>
    rw [e7,Zbi,Zbi]
    exact ih (fun g hg=> h g (ZfS _ hg)) _ _
      (SQ op (h op (by simp)) x y hxy)
end
section
open QAlgorithms Matrix
lemma QC (g:BoolGate) (xs:List Bool):
    BooleanPrograms.opValue g.op (xs.getD g.a false) (xs.getD (nJ g) false)=g.value xs:=by
  cases hg:g.op <;> simp [nJ,BooleanPrograms.opValue,BoolGate.value,hg]
lemma Sl {w N:ℕ} (gs:List BoolGate)
    (h:BooleanPrograms.Good N gs) (hf:N+gs.length ≤ w):
    (ir N gs h hf).length ≤ 3*gs.length:=by
  induction gs generalizing N with
  | nil=> simp [ir]
  | cons g gs ih=>
    simp only [ir,ZbP,ZaD]
    have hh:=Sm g.op
      (⟨g.a,by have:=(jy h).1;simp only [ZaD] at hf;omega⟩:Fin w)
      (⟨nJ g,by have:=me g (jy h);simp only [ZaD] at hf;omega⟩:Fin w)
      (⟨N,by simp only [ZaD] at hf;omega⟩:Fin w)
    have ht:=ih (N:=N+1) (rD h) (by simp only [ZaD] at hf;omega)
    have hh':=hh (by intro he;have:=congrArg ZaV he;have:=(jy h).1;dsimp at *;omega)
      (by intro he;have:=congrArg ZaV he;have:=me g (jy h);dsimp at *;omega)
    omega
lemma Vx {w N:ℕ} (g:BoolGate) (xs:List Bool) (hx:xs.length=N)
    (hh:g.a < N ∧ (g.op=BoolOp.not ∨ g.b < N)) (hN:N < w):
    ar (j_ g.op
      (⟨g.a,lt_trans hh.1 hN⟩:Fin w)
      (⟨nJ g,lt_trans (me g hh) hN⟩:Fin w)
      (⟨N,hN⟩:Fin w) (by intro h;have:=congrArg ZaV h;dsimp at this;omega)
      (by intro h;have he:=congrArg ZaV h;change nJ g=N at he;have:=me g hh;omega))
      (ko w xs)=ko w (xs++[g.value xs]):=by
  rw [TI]
  funext i
  by_cases hi:i.val=N
  · have hit:i=(⟨N,hN⟩:Fin w):=Zak hi
    subst i
    simp only [ZaK,ko]
    rw [QC,Zfd xs false (by omega),ZdV]
    rw [List.getD_append_right xs _ false N (by omega)]
    simp [hx]
  · rw [Zax (by intro he;exact hi (congrArg ZaV he))]
    dsimp only [ko]
    by_cases hil:i.val < xs.length
    · exact (List.getD_append xs _ false i.val hil).symm
    · rw [Zfd xs false (by omega),Zfd (xs++[g.value xs]) false (by simp only [ZbP,ZfJ];omega)]
lemma booleanListProgram_pad {w N:ℕ} (gs:List BoolGate)
    (h:BooleanPrograms.Good N gs) (hf:N+gs.length ≤ w)
    (xs:List Bool) (hx:xs.length=N):
    ar (ir N gs h hf) (ko w xs)=
      ko w (BooleanPrograms.values xs gs):=by
  induction gs generalizing N xs with
  | nil=> rfl
  | cons g gs ih=>
    rw [ir,cQ,Zbi]
    rw [Vx g xs hx (jy h)]
    exact ih (N:=N+1) (rD h) _ (xs++[g.value xs]) (by simp [hx])
lemma QQ {w q:ℕ} (op:BoolOp) (a b t:Fin w)
    (ha:a≠t) (hb:b≠t) (haq:a.val < q) (hbq:b.val < q) (htq:t.val < q):
    ∀ g ∈ j_ op a b t ha hb,fL q g:=by
  cases op <;> simp [j_,fL,haq,hbq,htq]
lemma QP {w N:ℕ} (gs:List BoolGate)
    (h:BooleanPrograms.Good N gs) (hf:N+gs.length ≤ w):
    ∀ op ∈ ir N gs h hf,fL (N+gs.length) op:=by
  induction gs generalizing N with
  | nil=> simp [ir]
  | cons g gs ih=>
    intro op hop
    rw [ir,List.mem_append] at hop
    rcases hop with hop|hop
    · apply QQ _ _ _ _ _ _ _ _ _ op hop
      · have:=(jy h).1;simp only [ZaD];omega
      · have:=me g (jy h);simp only [ZaD];omega
      · simp only [ZaD];omega
    · have ht:=ih (N:=N+1) (rD h) (by simp only [ZaD] at hf;omega) op hop
      simpa [Zdd,Nat.add_left_comm,ZcM] using ht
end
section
lemma R8 {w m:ℕ} (src:Fin m → Fin w) (dst:Fin m ↪ Fin w)
    (hd:∀ j k,src j≠dst k) (ks:List (Fin m)) (x:Bits w) (i:Fin w)
    (hi:∀ j ∈ ks,i≠dst j):
    ar (k5 src dst hd ks) x i=x i:=by
  induction ks generalizing x with
  | nil=> rfl
  | cons k ks ih=>
    simp only [k5,ZcE,e7,Zbi]
    change ar (k5 src dst hd ks)
      (bX (.bitXor (src k) (dst k) (hd k k)) x) i=_
    rw [ih _ (fun j hj=> hi j (ZfS _ hj))]
    simp [bX,iJ,Zag,hi k (by simp)]
lemma copyWireProgram_target {w m:ℕ} (src:Fin m → Fin w) (dst:Fin m ↪ Fin w)
    (hd:∀ j k,src j≠dst k) (ks:List (Fin m)) (hk:ks.Nodup) (x:Bits w) (j:Fin m):
    ar (k5 src dst hd ks) x (dst j)=
      if j ∈ ks then ZaG (x (src j)) (x (dst j)) else x (dst j):=by
  induction ks generalizing x with
  | nil=> simp [k5,ar]
  | cons k ks ih=>
    simp only [k5,ZcE,e7,Zbi]
    change ar (k5 src dst hd ks)
      (bX (.bitXor (src k) (dst k) (hd k k)) x) (dst j)=_
    rw [ih (List.nodup_cons.mp hk).2]
    have aav:bX (.bitXor (src k) (dst k) (hd k k)) x (src j)=x (src j):=by
      simp [bX,iJ,Zag,hd j k]
    rw [aav]
    by_cases hj:j=k
    · subst k
      have hnot:=(List.nodup_cons.mp hk).1
      simp [hnot,bX,iJ,Zag]
    · have ads:dst j≠dst k:=fun he=> hj (dst.injective he)
      simp [hj,bX,iJ,Zag,ads]
lemma Uy {w m:ℕ} (ops:List (eH w))
    (src:Fin m → Fin w) (dst:Fin m ↪ Fin w) (hd:∀ j k,src j≠dst k):
    (lE ops src dst hd).length=2*ops.length+m:=by
  simp [lE,k5,Nat.two_mul,Zdd,ZcM,Nat.add_left_comm]
lemma Vw {w m q:ℕ} (ops:List (eH w))
    (acA:∀ op ∈ ops,fL q op)
    (src:Fin m → Fin w) (dst:Fin m ↪ Fin w) (hd:∀ j k,src j≠dst k)
    (abR:∀ j,q ≤ (dst j).val) (x:Bits w) (i:Fin w) (hi:i.val < q):
    ar (lE ops src dst hd) x i=x i:=by
  let z:=ar ops x
  have adt:∀ i:Fin w,i.val < q →
      ar (k5 src dst hd (ZeA m)) z i=z i:=by
    intro i hi
    apply R8
    intro j hj he
    have:=abR j
    have hv:=congrArg ZaV he
    omega
  have hr:∀ op ∈ ops.reverse,fL q op:=by simpa using acA
  simp only [lE,cQ,Zbi]
  rw [Bo ops.reverse hr _ z adt i hi]
  exact congrFun (FT ops x) i
lemma Ux {w m q:ℕ} (ops:List (eH w))
    (acA:∀ op ∈ ops,fL q op)
    (src:Fin m → Fin w) (dst:Fin m ↪ Fin w) (hd:∀ j k,src j≠dst k)
    (abR:∀ j,q ≤ (dst j).val) (x:Bits w) (j:Fin m):
    ar (lE ops src dst hd) x (dst j)=
      ZaG (ar ops x (src j)) (x (dst j)):=by
  have hr:∀ op ∈ ops.reverse,fL q op:=by simpa using acA
  simp only [lE,cQ,Zbi]
  rw [zs ops.reverse hr _ (dst j) (abR j),
    copyWireProgram_target src dst hd _ (List.nodup_finRange m)]
  simp only [List.mem_finRange,if_true]
  rw [zs ops acA x (dst j) (abR j)]
end
section
open QAlgorithms Matrix
lemma yS {n m:ℕ} (C:BoolCircuit n m) (hC:C.WellFormed):
    (cG C hC).length ≤ 6*C.size+m:=by
  rw [cG,Uy]
  have h:=Sl (w:=n+C.size+m) C.gates hC.1 (by dsimp [BoolCircuit.size];omega)
  change _ ≤ 6*C.gates.length+m
  omega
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
lemma NP {a b:ℕ} (C:Circuit a b) (p:Bits C.wires ≃ Bits C.wires)
    (hU:circuitUnitary C=(ah p:Op (Bits C.wires)))
    (x:Bits C.wires) (y:Bits a):
    (circuitUnitary C*inputEmbedding C) x y=if x=p (dN C y) then 1 else 0:=by
  rw [hU,zL]
  simp only [ZaY,id_eq,xU,p.symm_apply_eq]
end
section
open QAlgorithms
lemma Aw {n m:ℕ} (C:BoolCircuit n m) (x:Bits n) (y:Bits m)
    (i:Fin (n+C.size+m)) (hi:i.val < n+C.size):
    c3 C x y i=ko _ (ZbF x) i:=by
  dsimp only [c3,ko]
  by_cases hin:i.val < n
  · simp [hin]
  · rw [dif_neg hin,dif_pos hi]
    exact (Zfd (ZbF x) false (by simp only [ZdW];omega)).symm
lemma zK {n m:ℕ} (C:BoolCircuit n m) (x:Bits n) (y:Bits m) (j:Fin m):
    c3 C x y (gV C j)=y j:=by
  have hn:¬ (n+C.size+j.val < n):=by omega
  have hq:¬ (n+C.size+j.val < n+C.size):=by omega
  simp [c3,gV,hn,hq]
lemma yR {n m:ℕ} (C:BoolCircuit n m) (hC:C.WellFormed)
    (x:Bits n) (y:Bits m):
    ar (cG C hC) (c3 C x y)=
      c3 C x (fun j=> ZaG (C.eval x j) (y j)):=by
  let P:=ir (w:=n+C.size+m) n C.gates hC.1 (by dsimp [BoolCircuit.size];omega)
  have hP:∀ op ∈ P,fL (n+C.size) op:=QP _ _ _
  have abR (j:Fin m):n+C.size ≤ (gV C j).val:=by dsimp [gV];omega
  funext i
  by_cases hi:i.val < n+C.size
  · have h:=Vw P hP (sT C hC) (gV C)
      (booleanSourceTarget_disjoint C hC) abR (c3 C x y) i hi
    change ar (lE P _ _ _) _ i=_
    rw [h,Aw C x y i hi,Aw C x _ i hi]
  · let j:Fin m:=⟨i.val-(n+C.size),by have:=i.isLt;omega⟩
    have he:i=gV C j:=by apply Zak;dsimp [gV,j];omega
    have aav:(sT C hC j).val < n+C.size:=hC.2 j
    have aa5:ar P (c3 C x y) (sT C hC j)=C.eval x j:=by
      rw [Bo P hP _ (ko _ (ZbF x))
        (Aw C x y) _ aav]
      rw [show P=ir n C.gates hC.1 (by dsimp [BoolCircuit.size];omega) from rfl,
        booleanListProgram_pad _ _ _ _ (by simp)]
      rfl
    rw [he]
    change ar (lE P _ _ _) _ _=_
    rw [Ux P hP _ _ _ abR,aa5,zK,zK]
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
lemma eq_update_iff {w:ℕ} (x y:Bits w) (t:Fin w) (b:Bool):
    x=Zag y t b ↔ (∀ s,s≠t → x s=y s) ∧ x t=b:=by
  constructor
  · rintro rfl
    exact ⟨fun s hs=> Zax hs _ _,by simp⟩
  · rintro ⟨h,ht⟩
    funext s
    by_cases hs:s=t
    · subst s
      simpa [Zag] using ht
    · simpa [Zag,hs] using h s hs
lemma Wp {w:ℕ} (t:Fin w) (U:Zab Bool ℂ) (y:Bits w):
    gateMatrix (.one t U)*ᵥbasisColumn y=
      ∑ b:Bool,(U:Op Bool) b (y t) • ak (Zag y t b):=by
  rw [matrix_mulVec_basisColumn]
  funext x
  simp only [Zcn,Zco,smul_eq_mul,ak,eq_update_iff,gateMatrix]
  cases hx:x t <;> simp [hx]
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
end
section
open QAlgorithms Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
lemma xL {a b:Type} [Fintype b] [DecidableEq b]
    (p:b ≃ b) (e f:a ↪ b) (h:∀ x,p (e x)=f x):
    (ah p:Op b)*aa e=aa f:=by
  rw [zL]
  ext i j
  simp only [ZaY,id_eq,aa,p.symm_apply_eq,h]
  split_ifs <;> rfl
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
lemma Js {a b:ℕ} (C:Circuit a b)
    (V:Matrix (Bits b) (Bits a) ℂ) (e₀:Environment C → Bool)
    (hV:circuitUnitary C*inputEmbedding C=aa (nw C e₀)*V)
    (X:Op (Bits a)):circuitChannel C X=V*X*Vᴴ:=by
  have hK (e:Environment C → Bool):p9 C e=if e=e₀ then V else 0:=by
    ext z y
    rw [p9,ZaY,id_eq,hV]
    simp only [Zav,aa,nw,
      Zas,Equiv.symm_apply_eq,Zbu,ZbM,
      ite_mul,one_mul,zero_mul]
    by_cases he:e=e₀
    · simp [he]
    · simp [he]
  rw [Nb]
  simp only [hK]
  rw [Zbw e₀]
  · simp
  · intro e he hne
    simp only [if_neg hne,Matrix.zero_mul,Matrix.conjTranspose_zero]
  · simp
lemma T_ {n:ℕ} (C:Circuit n n)
    (ho:∀ i,(C.output i).val=i.val) (x:Bits n):
    dZ C (dN C x)=(x,fun _=> false):=by
  apply ZaA
  · funext i
    change dN C x (C.output i)=x i
    have hi:(C.output i).val < n:=by rw [ho];exact i.isLt
    simp only [dN,dif_pos hi]
    congr 1
    exact Zak (ho i)
  · funext i
    have hn:n ≤ i.val.val:=by
      by_contra h
      have hi:i.val.val < n:=by omega
      apply i.property ⟨i.val.val,hi⟩
      apply Zak
      exact ho _
    change dN C x i.val=false
    simp only [dN,dif_neg (Nat.not_lt.mpr hn)]
lemma FA {n:ℕ} (C:Circuit n n)
    (ho:∀ i,(C.output i).val=i.val):
    aa (nw C (fun _=> false))=inputEmbedding C:=by
  ext z x
  rw [xU]
  simp only [aa,nw,Zas]
  have he:(dZ C).symm (x,fun _=> false)=dN C x:=by
    apply (dZ C).injective
    rw [Zbu,T_ C ho]
  simp only [he]
lemma PG {n:ℕ} (C:Circuit n n)
    (ho:∀ i,(C.output i).val=i.val) (V:Op (Bits n))
    (hV:circuitUnitary C*inputEmbedding C=inputEmbedding C*V) (X:Op (Bits n)):
    circuitChannel C X=V*X*Vᴴ:=by
  apply Js C V (fun _=> false)
  rw [FA C ho]
  exact hV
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
lemma zR {n b c:ℕ} (C:Circuit n b) (D:Circuit n c)
    (e:Fin C.wires ↪ Fin D.wires) (e₀:aS e → Bool)
    (hs:∀ x,aU e (dN D x)=(dN C x,e₀))
    (A:Op (Bits C.wires)) (V:Op (Bits n)) (hA:A*inputEmbedding C=inputEmbedding C*V):
    aP e A*inputEmbedding D=inputEmbedding D*V:=by
  let J:=aa (aJ e e₀)
  have hE:J*inputEmbedding C=inputEmbedding D:=by
    let f:Bits n ↪ Bits C.wires:=⟨dN C,HI C⟩
    have hf:inputEmbedding C=aa f:=by
      ext x y
      rw [xU]
      simp only [aa,f,Zas]
      split_ifs <;> simp_all
    rw [hf,inclusion_mul_inclusion]
    ext z x
    rw [xU]
    have he:aJ e e₀ (dN C x)=dN D x:=by
      apply (aU e).injective
      rw [aR,hs]
    simp only [aa,Zbz,Zas,f,he]
  rw [← hE,← Zad,liftWireMatrix_attach_intertwines,Zad,hA,
    ← Zad,hE]
lemma Jy {n b c:ℕ} (C:Circuit n b) (D:Circuit n c)
    (e:Fin C.wires ↪ Fin D.wires)
    (he:∀ i:Fin n,e ⟨i.val,lt_of_lt_of_le i.isLt C.input_fits⟩=
      ⟨i.val,lt_of_lt_of_le i.isLt D.input_fits⟩) (x:Bits n):
    aU e (dN D x)=(dN C x,fun _=> false):=by
  apply ZaA
  · funext j
    change dN D x (e j)=dN C x j
    by_cases hj:j.val < n
    · let i:Fin n:=⟨j.val,hj⟩
      have hj':j=(⟨i.val,lt_of_lt_of_le i.isLt C.input_fits⟩:Fin C.wires):=Zak rfl
      rw [hj',he]
      simp only [dN,dif_pos i.isLt]
    · have hei:¬(e j).val < n:=by
        intro hi
        let i:Fin n:=⟨(e j).val,hi⟩
        have hji:j=(⟨i.val,lt_of_lt_of_le i.isLt C.input_fits⟩:Fin C.wires):=by
          apply e.injective
          rw [he]
        have hv:=congrArg (fun k:Fin C.wires=> k.val) hji
        exact hj (hv ▸ i.isLt)
      simp only [dN,dif_neg hei,dif_neg hj]
  · funext j
    change dN D x j.val=false
    have hj:¬j.val.val < n:=by
      intro hi
      let i:Fin n:=⟨j.val.val,hi⟩
      apply j.property ⟨i.val,lt_of_lt_of_le i.isLt C.input_fits⟩
      rw [he]
    simp only [dN,dif_neg hj]
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
lemma wE {n:ℕ} (C D:Circuit n n)
    (hC:∀ i,(C.output i).val=i.val) (hD:∀ i,(D.output i).val=i.val):
    ∀ i,((b8 C D).output i).val=i.val:=by
  intro i
  have he:D.output i=(⟨i.val,lt_of_lt_of_le i.isLt D.input_fits⟩:Fin D.wires):=Zak (hD i)
  change (kL C D (D.output i)).val=i.val
  rw [he,Hw]
  exact hC i
lemma composeCircuit_clean_intertwines {n:ℕ} (C D:Circuit n n)
    (hC:∀ i,(C.output i).val=i.val) (U V:Op (Bits n))
    (hU:circuitUnitary C*inputEmbedding C=inputEmbedding C*U)
    (hV:circuitUnitary D*inputEmbedding D=inputEmbedding D*V):
    circuitUnitary (b8 C D)*inputEmbedding (b8 C D)=
      inputEmbedding (b8 C D)*(V*U):=by
  let E:Matrix (Bits (C.wires+D.wires)) (Bits n) ℂ:=inputEmbedding (b8 C D)
  have hfirst:aP (lD C D) (circuitUnitary C)*
      E=E*U:=by
    apply zR C (b8 C D) (lD C D)
      (fun _=> false) _ _ _ hU
    exact Jy C (b8 C D) (lD C D) (fun i=> rfl)
  have hsecond:aP (kL C D) (circuitUnitary D)*
      E=E*V:=by
    apply zR D (b8 C D) (kL C D)
      (fun _=> false) _ _ _ hV
    apply Jy
    intro i
    apply Zak
    have hv:=congrArg (fun j:Fin (C.wires+D.wires)=> j.val) (Hw C D i)
    exact hv.trans (hC i)
  let A:Op (Bits (C.wires+D.wires)):=circuitUnitary (b8 C D)
  have hA:A=aP (kL C D) (circuitUnitary D)*
      aP (lD C D) (circuitUnitary C):=Vn C D
  change A*E=E*(V*U)
  rw [hA,Zad,hfirst,← Zad,hsecond,Zad]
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
end
section
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
end
section
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
end
section
namespace HookContent
lemma YQ {B:ℕ} (i:Fin (B*B)):cellCode (codeCell i)=i.val:=by
  change (finProdFinEquiv (finProdFinEquiv.symm i)).val=i.val
  rw [Zbu]
end HookContent
end
section
namespace HookContent
lemma Xj {B:ℕ} {c d:HookGrid B} (he:rightCell c=some d):
    d.1=c.1 ∧ d.2.val=c.2.val+1:=by
  unfold rightCell at he
  split_ifs at he with h
  · have hd:=Option.some.inj he
    cases hd
    exact ⟨rfl,rfl⟩
lemma Yl {B:ℕ} {c d:HookGrid B} (he:downCell c=some d):
    d.1.val=c.1.val+1 ∧ d.2=c.2:=by
  unfold downCell at he
  split_ifs at he with h
  · have hd:=Option.some.inj he
    cases hd
    exact ⟨rfl,rfl⟩
lemma ZS {B:ℕ} (grid:HookGrid B → Bool) (state:JTState B):
    StepResult grid state (jtStep grid state):=by
  unfold jtStep
  dsimp only
  split_ifs with hs hdir
  · exact .fixed
  · cases hr:rightCell state.2 with
    | none=>exact .fixed
    | some d=>
      dsimp only
      cases hg:grid d with
      | false=>simp only [hg,cond_false];exact .fixed
      | true=>simp only [hg,cond_true];exact .right d hr hg
  · cases hd:downCell state.2 with
    | none=>exact .fixed
    | some d=>
      dsimp only
      cases hg:grid d with
      | false=>simp only [hg,cond_false];exact .fixed
      | true=>simp only [hg,cond_true];exact .down d hd hg
lemma Xk {B:ℕ} (grid:HookGrid B → Bool) (state:JTState B) (hs:grid state.2=true):
    grid (jtStep grid state).2=true:=by
  have hout:=ZS grid state
  generalize he:jtStep grid state=out at hout ⊢
  cases hout with
  | fixed=>exact hs
  | right d hd hg=>exact hg
  | down d hd hg=>exact hg
end HookContent
end
section
namespace HookContent
lemma SP {B:ℕ} {c d:HookGrid B} (hd:rightCell c=some d):
    cellContent d=cellContent c+1:=by
  obtain ⟨hr,hc⟩:=Xj hd
  simp only [cellContent,hr,hc,Zcw,Zcx]
  omega
lemma Za {B:ℕ} {c d:HookGrid B} (hd:downCell c=some d):
    cellContent d=cellContent c-1:=by
  obtain ⟨hr,hc⟩:=Yl hd
  simp only [cellContent,hr,hc,Zcw,Zcx]
  omega
lemma YS {B:ℕ} {c d:HookGrid B} (hd:rightCell c=some d):c≠d:=by
  intro he
  have hh:=Xj hd
  have hv:=congrArg (fun z:HookGrid B=>z.2.val) he
  omega
lemma ZB {B:ℕ} {c d:HookGrid B} (hd:downCell c=some d):c≠d:=by
  intro he
  have hh:=Yl hd
  have hv:=congrArg (fun z:HookGrid B=>z.1.val) he
  omega
lemma Yy {B:ℕ} (T:Filling B) {c d:HookGrid B} (hd:rightCell c=some d):
    let U:=Zag (Zag T c (T d+1)) d (T c)
    shiftedFilling U c=shiftedFilling T d ∧ shiftedFilling U d=shiftedFilling T c+1:=by
  dsimp only [shiftedFilling]
  rw [Zax (YS hd),ZaK,ZaK]
  have hc:=SP hd
  constructor <;> omega
lemma Y_ {B:ℕ} (T:Filling B) {c d:HookGrid B} (hd:downCell c=some d):
    let U:=Zag (Zag T c (T d-1)) d (T c)
    shiftedFilling U c=shiftedFilling T d ∧ shiftedFilling U d=shiftedFilling T c-1:=by
  dsimp only [shiftedFilling]
  rw [Zax (ZB hd),ZaK,ZaK]
  have hc:=Za hd
  constructor <;> omega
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
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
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
end
section
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
end
section
open BooleanPrograms
end
section
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
end
section
open Matrix
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise ENNReal
lemma UG {a b r:Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq r]
    (T:Op a →ₗ[ℂ] Op b) (u v:r) (i j:a):
    stabilize T (ZaZ (u,i) (v,j) (1:ℂ))=
      Zam (ZaZ u v (1:ℂ)) (T (ZaZ i j (1:ℂ))):=by
  have hb (p q:r):
      (fun x y=> ZaZ (u,i) (v,j) (1:ℂ) (p,x) (q,y))=
        if p=u ∧ q=v then ZaZ i j (1:ℂ) else 0:=by
    ext x y
    by_cases hp:p=u <;> by_cases hq:q=v
    <;> simp_all [ZdS,Prod.ext_iff,eq_comm,ite_and]
  ext p q
  change T (fun x y=> ZaZ (u,i) (v,j) (1:ℂ) (p.1,x) (q.1,y)) p.2 q.2=_
  rw [hb]
  by_cases hp:p.1=u <;> by_cases hq:q.1=v
  <;> simp_all [ZdS,Zam,ZbL,eq_comm]
lemma MN {a b:Type} [Fintype a] [Fintype b]
    (T:Op a →ₗ[ℂ] Op b) {δ:ℝ} (hδ:0 ≤ δ) (hT:diamond T ≤ ZaX δ) (i j:a):
    Zau (T (ZaZ i j (1:ℂ))) ≤ δ:=by
  let Y:Op (a×a):=ZaZ (i,i) (i,j) 1
  have hY:Zau Y ≤ 1:=by rw [UF]
  have h:=(yk T _).mp hT Y hY
  change ZaX (Zau (stabilize T (ZaZ (i,i) (i,j) (1:ℂ)))) ≤ _ at h
  rw [UG,Dt] at h
  exact (ENNReal.ofReal_le_ofReal_iff hδ).mp h
lemma F6 {a:Type} [Fintype a] [DecidableEq a] (Y:Op a):
    Y=∑ i,∑ j,Y i j • ZaZ i j (1:ℂ):=by
  ext x y
  simp [ZbJ,Zcf,ZdS,ite_and]
lemma Xu {a b r:Type} [Fintype a] [Fintype b] [Fintype r]
    (T:Op a →ₗ[ℂ] Op b) (Y:Op (r×a)):
    stabilize T Y=∑ u:r,∑ v:r,∑ i:a,∑ j:a,
      Y (u,i) (v,j) • Zam (ZaZ u v (1:ℂ)) (T (ZaZ i j (1:ℂ))):=by
  have h:=F6 Y
  have hlin:=congrArg (cZ (r:=r) T) h
  simp only [map_sum,map_smul] at hlin
  change stabilize T Y=∑ p:r×a,∑ q:r×a,
    Y p q • stabilize T (ZaZ p q (1:ℂ)) at hlin
  simp only [Zbx,UG] at hlin
  rw [hlin]
  apply Zaj rfl
  intro u _
  rw [ZbX]
lemma EL {a b r:Type} [Fintype a] [Fintype b] [Fintype r]
    (T:Op a →ₗ[ℂ] Op b) {δ:ℝ} (hδ:0 ≤ δ)
    (hT:∀ i j:a,Zau (T (ZaZ i j (1:ℂ))) ≤ δ)
    (Y:Op (r×a)):
    Zau (stabilize T Y) ≤
      (Zaa r:ℝ)^2 * (Zaa a:ℝ)^2 * Zau Y * δ:=by
  rw [Xu]
  calc
    _ ≤ ∑ u:r,∑ v:r,∑ i:a,∑ j:a,
        Zau (Y (u,i) (v,j) • Zam (ZaZ u v (1:ℂ))
          (T (ZaZ i j (1:ℂ)))):=by
      apply (zm _ _).trans
      apply ZbV
      intro u _
      apply (zm _ _).trans
      apply ZbV
      intro v _
      apply (zm _ _).trans
      apply ZbV
      intro i _
      exact zm _ _
    _ ≤ ∑ _u:r,∑ _v:r,∑ _i:a,∑ _j:a,Zau Y * δ:=by
      apply ZbV
      intro u _
      apply ZbV
      intro v _
      apply ZbV
      intro i _
      apply ZbV
      intro j _
      rw [KE,Dt]
      exact mul_le_mul (VG Y (u,i) (v,j)) (hT i j)
        (Fl _) (Fl _)
    _=_:=by simp only [Zci,ZbY,nsmul_eq_mul];ring
lemma Jj {a b c:Type} [Fintype a] [Fintype b] [Fintype c]
    [Nonempty a] [Nonempty b]
    (T:Op b →ₗ[ℂ] Op c) {δ:ℝ} (hδ:0 ≤ δ) (hT:diamond T ≤ ZaX δ)
    (S:Op a →ₗ[ℂ] Op b) (hS:Zbl S):
    diamond (T.comp S) ≤ ZaX ((Zaa a:ℝ)^2 * (Zaa b:ℝ)^2 * δ):=by
  apply (yk _ _).mpr
  intro Y hY
  have he:stabilize (T.comp S) Y=stabilize T (stabilize S Y):=rfl
  rw [he]
  apply ZcP
  have hunit:=MN T hδ hT
  have hb:=EL T hδ hunit (stabilize S Y)
  have hc:Zau (stabilize S Y) ≤ 1:=by
    exact (traceNorm_positive_TP_contraction (cZ (r:=a) S)
      (xH S hS.1)
      (yi S hS.2) Y).trans hY
  calc
    _ ≤ (Zaa a:ℝ)^2 * (Zaa b:ℝ)^2 *
        Zau (stabilize S Y) * δ:=hb
    _ ≤ _:=by
      have hf:0 ≤ (Zaa a:ℝ)^2 * (Zaa b:ℝ)^2:=by positivity
      have h:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hf) hδ
      simpa only [mul_one] using h
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise ENNReal
lemma Sz {a:Type} [Fintype a] (X:Op a):
    Zau X ≤ ∑ i,∑ j,‖X i j‖:=by
  calc
    _=Zau (∑ i,∑ j,X i j • ZaZ i j (1:ℂ)):=
      congrArg Zau (F6 X)
    _ ≤ ∑ i,Zau (∑ j,X i j • ZaZ i j (1:ℂ)):=zm _ _
    _ ≤ _:=by
      apply ZbV
      intro i hi
      apply (zm _ _).trans
      simp only [KE,UF,mul_one]
      exact le_rfl
lemma traceNorm_le_card_sq_entry_bound {a:Type} [Fintype a]
    (X:Op a) (δ:ℝ) (hX:∀ i j,‖X i j‖ ≤ δ):
    Zau X ≤ (Zaa a:ℝ)^2*δ:=by
  apply (Sz X).trans
  calc
    (∑ i,∑ j,‖X i j‖) ≤ ∑ _i:a,∑ _j:a,δ:=
      ZbV (fun i hi=> ZbV (fun j hj=> hX i j))
    _=_:=by simp only [Zci,ZbY,nsmul_eq_mul];ring
lemma MO {a b:Type} [Fintype a] [Fintype b]
    (T:Op a →ₗ[ℂ] Op b) (δ:ℝ) (hδ:0 ≤ δ)
    (hT:∀ i j,Zau (T (ZaZ i j (1:ℂ))) ≤ δ):
    diamond T ≤ ZaX ((Zaa a:ℝ)^4*δ):=by
  apply (yk _ _).mpr
  intro Y hY
  apply ZcP
  have h:=EL T hδ hT Y
  calc
    _ ≤ (Zaa a:ℝ)^2*(Zaa a:ℝ)^2*Zau Y*δ:=h
    _ ≤ (Zaa a:ℝ)^2*(Zaa a:ℝ)^2*1*δ:=by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hY (by positivity)) hδ
    _=_:=by ring
lemma Fi {a b:Type} [Fintype a] [Fintype b]
    (T:Op a →ₗ[ℂ] Op b) (δ:ℝ) (hδ:0 ≤ δ)
    (hT:∀ i j k l,‖T (ZaZ i j (1:ℂ)) k l‖ ≤ δ):
    diamond T ≤ ZaX ((Zaa a:ℝ)^4*(Zaa b:ℝ)^2*δ):=by
  have h:=MO T ((Zaa b:ℝ)^2*δ) (by positivity)
    (fun i j=> traceNorm_le_card_sq_entry_bound _ δ (hT i j))
  simpa only [mul_assoc] using h
lemma K4 {a:Type} [Fintype a]
    (U:Op a) (i j k l:a):
    (U*ZaZ i j (1:ℂ)*Uᴴ) k l=U k i*star (U l j):=by
  simp [Zav,ZdS,ZaH,ite_and]
lemma Nk {a:Type} [Fintype a]
    (U V:Zab a ℂ) (δ:ℝ) (hδ:0 ≤ δ)
    (hUV:∀ i j,‖(U:Op a) i j-(V:Op a) i j‖ ≤ δ) (i j k l:a):
    ‖((U:Op a)*ZaZ i j (1:ℂ)*(U:Op a)ᴴ-
      (V:Op a)*ZaZ i j (1:ℂ)*(V:Op a)ᴴ) k l‖ ≤ 2*δ:=by
  rw [Matrix.sub_apply,K4,K4]
  have aaR:(U:Op a) k i*star ((U:Op a) l j)-(V:Op a) k i*star ((V:Op a) l j)=
      ((U:Op a) k i-(V:Op a) k i)*star ((U:Op a) l j)+
        (V:Op a) k i*star ((U:Op a) l j-(V:Op a) l j):=by rw [star_sub];ring
  rw [aaR]
  calc
    _ ≤ ‖((U:Op a) k i-(V:Op a) k i)*star ((U:Op a) l j)‖+
        ‖(V:Op a) k i*star ((U:Op a) l j-(V:Op a) l j)‖:=norm_add_le _ _
    _ ≤ δ*1+1*δ:=by
      simp only [norm_mul,norm_star]
      exact add_le_add (mul_le_mul (hUV k i) (entry_norm_bound_of_unitary U.property l j)
        (norm_nonneg _) hδ) (mul_le_mul (entry_norm_bound_of_unitary V.property k i) (hUV l j)
        (norm_nonneg _) (by norm_num))
    _=_:=by ring
lemma Eo {a:Type} [Fintype a]
    (U V:Zab a ℂ) (δ:ℝ) (hδ:0 ≤ δ)
    (hUV:∀ i j,‖(U:Op a) i j-(V:Op a) i j‖ ≤ δ):
    diamond (fun X=> (U:Op a)*X*(U:Op a)ᴴ-(V:Op a)*X*(V:Op a)ᴴ) ≤
      ZaX (2*(Zaa a:ℝ)^6*δ):=by
  let T:=f4 (U:Op a)-f4 (V:Op a)
  have hu:∀ i j k l,‖T (ZaZ i j (1:ℂ)) k l‖ ≤ 2*δ:=by
    intro i j k l
    change ‖((U:Op a)*ZaZ i j (1:ℂ)*(U:Op a)ᴴ-
      (V:Op a)*ZaZ i j (1:ℂ)*(V:Op a)ᴴ) k l‖ ≤ 2*δ
    exact Nk U V δ hδ hUV i j k l
  have h:=Fi T (2*δ) (by positivity) hu
  have he:(Zaa a:ℝ)^4*(Zaa a:ℝ)^2*(2*δ)=2*(Zaa a:ℝ)^6*δ:=by ring
  rw [he] at h
  exact h
lemma Pr {a:Type} [Fintype a] [da:DecidableEq a]
    (U V:Zab a ℂ) (δ:ℝ) (hδ:0 ≤ δ)
    (hUV:∀ i j,‖(U:Op a) i j-(V:Op a) i j‖ ≤ δ):
    diamond (fun X=> (U:Op a)*X*(U:Op a)ᴴ-(V:Op a)*X*(V:Op a)ᴴ) ≤
      ZaX (2*(Zaa a:ℝ)^6*δ):=by
  have hda:da=Zdu a:=ZcR _ _
  cases hda
  exact Eo U V δ hδ hUV
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise ENNReal
lemma realRotationUnitary_apply (θ:ℝ) (i j:Bool):
    (bn θ:Op Bool) i j=
      if i then (if j then (ZcV θ:ℂ) else (Zcq θ:ℂ))
      else (if j then -(Zcq θ:ℂ) else (ZcV θ:ℂ)):=by
  cases i <;> cases j <;> simp only [bn,qr,qX,
    Zbf,Bool.true_eq_false,if_false,if_true,star_neg,Zcs,map_neg,Zdi,neg_neg]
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
end
section
open Matrix
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
end
section
set_option maxHeartbeats 1000000
open Matrix
open QAlgorithms.Papers.Independent.Renew46.P26
end
section
open QAlgorithms.Papers.Independent.Renew46.P26
end
section
open QAlgorithms.Papers.Independent.Renew46.P26
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
end
section
open BooleanPrograms
open QAlgorithms.Papers.Independent.Renew46.P26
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
lemma V7 {w v:ℕ} (e:Fin w ↪ Fin v) (op:eH w):
    bX (jj e op)=fT e (bX op):=by
  apply ZcU
  intro x
  funext i
  by_cases hi:∃ j,e j=i
  · obtain ⟨j,rfl⟩:=hi
    rw [mI]
    cases op <;> simp [jj,bX,mH,iJ,o3,
      Zag,e.injective.eq_iff]
  · have hn:∀ j,e j≠i:=by simpa only [not_exists] using hi
    rw [nW e _ x ⟨i,hn⟩]
    cases op with
    | bitNot t=>
      have ht:i≠e t:=Zbg (hn t)
      simp [jj,bX,mH,Zag,ht]
    | bitXor a t h=>
      have ht:i≠e t:=Zbg (hn t)
      simp [jj,bX,iJ,Zag,ht]
    | bitAndXor a b t ha hb=>
      have ht:i≠e t:=Zbg (hn t)
      simp [jj,bX,o3,Zag,ht]
lemma XD {w v:ℕ} (e:Fin w ↪ Fin v) (p q:Bits w ≃ Bits w):
    fT e (p.trans q)=(fT e p).trans (fT e q):=by
  apply ZcU
  intro x
  apply (aU e).injective
  simp only [Zbi,gN]
lemma X9 {w v:ℕ} (e:Fin w ↪ Fin v):
    fT e (ZaB _)=ZaB _:=by
  apply ZcU
  intro x
  apply (aU e).injective
  simp only [gN,ZdU]
lemma yG {w v:ℕ} (e:Fin w ↪ Fin v) (ops:List (eH w)):
    ar (ops.map (jj e))=fT e (ar ops):=by
  induction ops with
  | nil=> exact (X9 e).symm
  | cons op ops ih=>
    rw [ZcE,e7,e7,
      ih,V7,XD]
lemma yy {w v:ℕ} (e:Fin w ↪ Fin v)
    (ops:List (eH w)) (x:Bits v) (i:Fin w):
    ar (ops.map (jj e)) x (e i)=
      ar ops (fun j=> x (e j)) i:=by
  rw [yG,mI]
lemma yh {w v:ℕ} (e:Fin w ↪ Fin v)
    (ops:List (eH w)) (x:Bits v) (i:Fin v) (hi:∀ j,e j≠i):
    ar (ops.map (jj e)) x i=x i:=by
  rw [yG]
  exact nW e _ x ⟨i,hi⟩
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
lemma JN (n r:ℕ):
    2*(2^n:ℝ)^6*((2:ℝ)^(r+6*n+1))⁻¹=((2:ℝ)^r)⁻¹:=by
  have he:(2:ℝ)^(r+6*n+1)=(2:ℝ)^r*((2:ℝ)^n)^6*2:=by
    rw [pow_succ]
    have he':r+6*n=r+n*6:=by omega
    rw [he',pow_add,pow_mul]
  rw [he]
  field_simp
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
lemma xS {n v:ℕ} (e:Fin n ↪ Fin v) (env:aS e → Bool)
    (x:Bits n) (i:Fin n):aJ e env x (e i)=x i:=
  congrFun (congrArg ZaU (aR e env x)) i
lemma zD {n v:ℕ} (e:Fin n ↪ Fin v) (env:aS e → Bool)
    (x:Bits n) (i:aS e):aJ e env x i.val=env i:=
  congrFun (congrArg Zbb (aR e env x)) i
lemma w_ {a b:ℕ} (C:Circuit a b):
    inputEmbedding C=aa (⟨dN C,HI C⟩:Bits a ↪ Bits C.wires):=by
  ext x y
  rw [xU]
  simp only [aa,Zas]
  split_ifs <;> simp_all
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
end
section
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
end
section
set_option maxHeartbeats 1000000
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
end
section
open QAlgorithms
lemma WR {a b s t:ℕ} (x:Bits a) (z:Bits b)
    (i:Fin (a+s+b)):
    c7 s t x z (qW a b s t i)=
      if h:i.val < a then x ⟨i.val,h⟩ else
        if h':i.val < a+s then false else z ⟨i.val-(a+s),by omega⟩:=by
  have hi:i.val < a+s+b:=i.isLt
  simp only [c7,qW,Zas,hi,dif_pos]
lemma Ao {a b s t:ℕ} (x:Bits a) (z:Bits b)
    (i:Fin (a+s+b+t)) (hi:a+s+b ≤ i.val):c7 s t x z i=false:=by
  simp only [c7]
  split_ifs <;> first | rfl | omega
lemma Wb {a b s t:ℕ} (x:Bits a) (z:Bits b)
    (i:Fin (b+t+a)):
    c7 s t x z (jG a b s t i)=
      if h:i.val < b then z ⟨i.val,h⟩ else
        if h':i.val < b+t then false else x ⟨i.val-(b+t),by omega⟩:=by
  by_cases hi:i.val < b+t
  · have hna:¬ (a+s+i.val < a):=by omega
    have hns:¬ (a+s+i.val < a+s):=by omega
    have abh:a+s+i.val < a+s+b ↔ i.val < b:=by omega
    simp only [jG,Zas,dif_pos hi,c7,
      hna,hns,dif_neg,abh]
    by_cases hib:i.val < b
    · simp [hib]
    · simp [hib,hi]
  · have hsmall:i.val-(b+t) < a:=by have:=i.isLt;omega
    have hnb:¬ (i.val < b):=by omega
    simp only [jG,Zas,dif_neg hi,c7,
      hsmall,dif_pos,hnb]
    simp [hi]
lemma DH {a b s t:ℕ} (i:Fin (a+s+b+t))
    (hi:i.val < a ∨ a+s ≤ i.val):∃ j,jG a b s t j=i:=by
  rcases hi with hi|hi
  · let j:Fin (b+t+a):=⟨b+t+i.val,by omega⟩
    refine ⟨j,?_⟩
    apply Zak
    have hj:¬ (j.val < b+t):=by dsimp [j];omega
    simp [jG,j,hj]
  · let j:Fin (b+t+a):=⟨i.val-(a+s),by have:=i.isLt;omega⟩
    refine ⟨j,?_⟩
    apply Zak
    have hj:j.val < b+t:=by dsimp [j];have:=i.isLt;omega
    simp [jG,j,hj]
    omega
lemma injectionState_work {a b s t:ℕ} (x:Bits a) (z:Bits b)
    (i:Fin (a+s+b+t)) (ha:a ≤ i.val) (hs:i.val < a+s):
    c7 s t x z i=false:=by
  simp only [c7,dif_neg (Nat.not_lt.mpr ha),dif_pos hs]
end
section
open QAlgorithms
lemma Yi {a b:ℕ} (F:BoolCircuit a b) (hF:F.WellFormed) (t:ℕ)
    (x:Bits a) (z:Bits b):
    ar ((cG F hF).map (jj (qW a b F.size t)))
      (c7 F.size t x z)=c7 F.size t x (fun j=> ZaG (F.eval x j) (z j)):=by
  let e:=qW a b F.size t
  have aai (y:Bits b):(fun j=> c7 F.size t x y (e j))=c3 F x y:=by
    funext j
    exact WR x y j
  funext i
  by_cases hi:i.val < a+F.size+b
  · let j:Fin (a+F.size+b):=⟨i.val,hi⟩
    have he:e j=i:=Zak rfl
    rw [← he,yy,aai,yR]
    exact (congrFun (aai (fun j=> ZaG (F.eval x j) (z j))) j).symm
  · have hn:∀ j,e j≠i:=by
      intro j he
      have hv:=congrArg ZaV he
      change j.val=i.val at hv
      have:=j.isLt
      omega
    rw [yh _ _ _ i hn]
    rw [Ao _ _ i (by omega),Ao _ _ i (by omega)]
lemma Xv {a b:ℕ} (G:BoolCircuit b a) (hG:G.WellFormed) (s:ℕ)
    (x:Bits a) (z:Bits b):
    ar ((cG G hG).map (jj (jG a b s G.size)))
      (c7 s G.size x z)=c7 s G.size (fun j=> ZaG (G.eval z j) (x j)) z:=by
  let e:=jG a b s G.size
  have aai (y:Bits a):(fun j=> c7 s G.size y z (e j))=c3 G z y:=by
    funext j
    exact Wb y z j
  funext i
  by_cases hi:∃ j,e j=i
  · obtain ⟨j,rfl⟩:=hi
    rw [yy,aai,yR]
    exact (congrFun (aai (fun j=> ZaG (G.eval z j) (x j))) j).symm
  · have hn:∀ j,e j≠i:=by simpa only [not_exists] using hi
    have hlo:a ≤ i.val:=by
      by_contra hh
      exact hi (DH i (Or.inl (by omega)))
    have hhi:i.val < a+s:=by
      by_contra hh
      exact hi (DH i (Or.inr (by omega)))
    rw [yh _ _ _ i hn,
      injectionState_work _ _ i hlo hhi,injectionState_work _ _ i hlo hhi]
lemma injectionProgram_apply {a b:ℕ} (F:BoolCircuit a b) (hF:F.WellFormed)
    (G:BoolCircuit b a) (hG:G.WellFormed) (hGF:∀ x,G.eval (F.eval x)=x) (x:Bits a):
    ar (p7 F hF G hG) (c7 F.size G.size x (fun _=> false))=
      c7 F.size G.size (fun _=> false) (F.eval x):=by
  rw [p7,cQ,Zbi,Yi]
  have hz:(fun j=> ZaG (F.eval x j) false)=F.eval x:=by funext j;cases F.eval x j <;> rfl
  rw [hz,Xv,hGF x]
  have hx:(fun j=> ZaG (x j) (x j))=(fun _=> false):=by funext j;cases x j <;> rfl
  rw [hx]
lemma Ue {a b:ℕ} (F:BoolCircuit a b) (hF:F.WellFormed)
    (G:BoolCircuit b a) (hG:G.WellFormed):
    (p7 F hF G hG).length ≤ 6*(F.size+G.size)+a+b:=by
  have hf:=yS F hF
  have hg:=yS G hG
  simp only [p7,ZbP,ZcQ]
  omega
end
section
open QAlgorithms Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
lemma WS {a b:ℕ} (F:BoolCircuit a b) (hF:F.WellFormed)
    (G:BoolCircuit b a) (hG:G.WellFormed) (x:Bits a):
    dN (vQ F hF G hG) x=c7 F.size G.size x (fun _=> false):=by
  funext i
  by_cases hi:i.val < a
  · simp [dN,c7,hi]
  · simp [dN,c7,hi]
lemma Wc {a b s t:ℕ} (x:Bits a) (z:Bits b) (j:Fin b):
    c7 s t x z (ux a b s t j)=z j:=by
  have hn:¬ (a+s+j.val < a):=by omega
  have hs:¬ (a+s+j.val < a+s):=by omega
  have hb:a+s+j.val < a+s+b:=by omega
  simp [c7,ux,hn,hs,hb]
end
section
open Matrix
open scoped Matrix ComplexConjugate
lemma SU {n w:ℕ} (hn:n ≤ w) (ops:List (eH w)):
    circuitSize (k0 hn ops) ≤ w+5*ops.length:=
  Zcu (n4 ops) w
lemma zQ {a b:Type} [Fintype a] [DecidableEq a]
    (A:Matrix b a ℂ) (p:a ≃ a):A*(ah p:Op a)=A.submatrix id p:=by
  ext x y
  simp [Zav,eo,mul_ite]
lemma RA {n w:ℕ} (hn:n ≤ w) (ops:List (eH w))
    (p:Bits n ≃ Bits n)
    (h:∀ x,ar ops (lL (w:=w) x)=lL (w:=w) (p x)):
    circuitUnitary (k0 hn ops)*inputEmbedding (k0 hn ops)=
      inputEmbedding (k0 hn ops)*(ah p:Op (Bits n)):=by
  have hU:circuitUnitary (k0 hn ops)=
      (ah (ar ops):Op (Bits w)):=
    nL ops
  rw [zQ]
  ext x y
  rw [NP _ _ hU]
  change (if x=ar ops (lL y) then (1:ℂ) else 0)=_
  rw [h]
  change (if x=lL (p y) then (1:ℂ) else 0)=inputEmbedding (k0 hn ops) x (p y)
  rw [xU]
  rfl
end
section
set_option maxHeartbeats 1000000
lemma Oa (n s t:ℕ):
    ∃ ops:List (eH (n+s+n+t)),ops.length ≤ 3*n ∧
      ∀ z:Bits n,ar ops (c7 s t (fun _:Fin n=> false) z)=
        lL z:=by
  let u:=injectionPrefixWire n s t
  let v:=ux n n s t
  have hd:∀ i j,u i≠v j:=by
    intro i j he
    have hval:=congrArg (fun k:Fin (n+s+n+t)=> k.val) he
    change i.val=n+s+j.val at hval
    have:=i.isLt
    omega
  obtain ⟨ops,hlen,hu,hv,ho⟩:=exists_disjointWireSwaps u v hd
  refine ⟨ops,hlen,?_⟩
  intro z
  funext k
  by_cases hk:k.val < n
  · let j:Fin n:=⟨k.val,hk⟩
    have he:u j=k:=Zak rfl
    rw [← he,hu]
    rw [Wc]
    change z j=(if h:j.val<n then z ⟨j.val,h⟩ else false)
    rw [dif_pos j.isLt]
  · by_cases ac0:n+s ≤ k.val ∧ k.val < n+s+n
    · let j:Fin n:=⟨k.val-(n+s),by omega⟩
      have he:v j=k:=by
        apply Zak
        change n+s+j.val=k.val
        dsimp only [j]
        omega
      rw [← he,hv]
      have acf:¬(v j).val < n:=by change ¬n+s+j.val<n;omega
      have aav:c7 s t (fun _:Fin n=> false) z (u j)=false:=by
        change (if h:j.val<n then false else _)=false
        rw [dif_pos j.isLt]
      rw [aav]
      unfold lL
      rw [dif_neg acf]
    · have hku:∀ i,u i≠k:=by
        intro i he
        have hval:=congrArg (fun p:Fin (n+s+n+t)=> p.val) he
        change i.val=k.val at hval
        have:=i.isLt
        omega
      have hkv:∀ i,v i≠k:=by
        intro i he
        have hval:=congrArg (fun p:Fin (n+s+n+t)=> p.val) he
        change n+s+i.val=k.val at hval
        have:=i.isLt
        omega
      rw [ho _ _ hku hkv]
      simp only [lL,dif_neg hk,c7]
      split_ifs <;> first | rfl | omega
end
section
set_option maxHeartbeats 1000000
open Matrix
open scoped Matrix ComplexConjugate
open BooleanPrograms
lemma clean_booleanPermutationCircuit {n sp sq:ℕ} (p:Bits n ≃ Bits n)
    (hp:aj p sp) (hq:aj p.symm sq):
    ∃ C:Circuit n n,circuitSize C ≤ 27*n+31*(sp+sq) ∧
      (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*(ah p:Op (Bits n)):=by
  obtain ⟨F,hF,hFs,acu⟩:=OZ hp
  obtain ⟨G,hG,hGs,adw⟩:=OZ hq
  obtain ⟨acE,adS,ab4⟩:=Oa n F.size G.size
  let ops:=p7 F hF G hG++acE
  let hn:n ≤ n+F.size+n+G.size:=by omega
  let C:=k0 hn ops
  have hGF:∀ x,G.eval (F.eval x)=x:=by
    intro x
    rw [acu,adw,p.symm_apply_apply]
  have abV (x:Bits n):lL (w:=n+F.size+n+G.size) x=
      c7 F.size G.size x (fun _:Fin n=> false):=by
    change dN (vQ F hF G hG) x=_
    exact WS F hF G hG x
  have abO (x:Bits n):ar ops (lL x)=lL (p x):=by
    rw [cQ,Zbi,abV,
      injectionProgram_apply F hF G hG hGF,ab4,acu]
  refine ⟨C,?_,fun _=> rfl,RA hn ops p abO⟩
  have hs:=SU hn ops
  have hl:=Ue F hF G hG
  simp only [ops,ZbP] at hs
  dsimp only [C,ops]
  omega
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
end
section
set_option maxHeartbeats 1000000
open Matrix
open scoped Matrix ComplexConjugate
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
end
section
set_option maxHeartbeats 200000
open Matrix
open scoped Matrix ComplexConjugate
open BooleanPrograms
end
section
namespace NaturalPolynomialBound
variable {ι:Type} {B f g:ι → ℕ}
lemma constant (B:ι → ℕ) (c:ℕ):NaturalPolynomialBound B (fun _=> c):=
  ⟨c,0,by intro x;simp⟩
lemma base (B:ι → ℕ):NaturalPolynomialBound B B:=⟨1,1,by intro x;simp⟩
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
lemma wL (hB:∀ x,1 ≤ B x) (hq:NaturalPolynomialBound B q):
    NaturalPolynomialBound B (fun x=> eZ (q x)):=by
  unfold eZ mY oJ uj ta
  with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
lemma zP (hB:∀ x,1 ≤ B x)
    (hn:NaturalPolynomialBound B n) (hq:NaturalPolynomialBound B q):
    NaturalPolynomialBound B (fun x=> qL (n x) (q x)):=by
  have hw:=wL hB hq
  unfold qL
  with_reducible first | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
  all_goals with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
lemma AW (hB:∀ x,1 ≤ B x) (hn:NaturalPolynomialBound B n):
    NaturalPolynomialBound B (fun x=> fC (n x)):=by
  unfold fC
  with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
lemma y9 (hB:∀ x,1 ≤ B x)
    (hn:NaturalPolynomialBound B n):
    NaturalPolynomialBound B (fun x=> kH (n x)):=by
  have hN:NaturalPolynomialBound B (fun x=> n x*n x):=hn.mul hn
  have hH:=AW hB hn
  have hL:NaturalPolynomialBound B (fun x=> dA (n x*n x) (fC (n x))):=by
    unfold dA
    with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
  have hW:=wL hB hL
  have hWH:=wL hB hH
  have acn:NaturalPolynomialBound B (fun x=> mY (dA (n x*n x) (fC (n x)))):=by
    unfold mY oJ
    with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
  unfold kH successorWeightInputCost ub
    uc l3 tu
    sR t3 vF qL
  with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
end
section
set_option maxHeartbeats 400000
open Matrix
open scoped Matrix ComplexConjugate ENNReal
variable {ι:Type} {B a b A sp sq r n:ι → ℕ}
lemma w9 (hB:∀ x,1 ≤ B x)
    (ha:NaturalPolynomialBound B a) (hb:NaturalPolynomialBound B b)
    (hA:NaturalPolynomialBound B A) (hp:NaturalPolynomialBound B sp)
    (hq:NaturalPolynomialBound B sq) (hr:NaturalPolynomialBound B r):
    NaturalPolynomialBound B (fun x=> gk (a x) (b x) (A x) (sp x) (sq x) (r x)):=by
  unfold gk tj oO om
  with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
lemma y8 (hB:∀ x,1 ≤ B x)
    (hn:NaturalPolynomialBound B n):
    NaturalPolynomialBound B (fun x=> ct (n x)):=by
  have hN:=hn.mul hn
  have hq:=hN.xE
  unfold ct qubits
  with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
lemma DW (hB:∀ x,1 ≤ B x)
    (hn:NaturalPolynomialBound B n):
    NaturalPolynomialBound B (fun x=> uT (n x)):=by
  have hN:=hn.mul hn
  have hH:=AW hB hn
  unfold uT dA
  with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
lemma zo (hB:∀ x,1 ≤ B x)
    (hn:NaturalPolynomialBound B n) (hr:NaturalPolynomialBound B r):
    NaturalPolynomialBound B (fun x=> n2 (n x) (r x)):=by
  have hN:=hn.mul hn
  have hq:NaturalPolynomialBound B (fun x=> qubits (n x*n x)):=hN.xE
  have hW:=y8 hB hn
  have hA:=DW hB hn
  have hs:=y9 hB hn
  have hp:NaturalPolynomialBound B (fun x=> r x+(ct (n x)+2)*(n x*n x-1)):=by
    with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
  have hc:=w9 hB hN hq hA hs hs hp
  unfold n2
  with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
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
lemma ym (hF:∀ x,1 ≤ F x)
    (hB:NaturalPolynomialBound F B) (hq:NaturalPolynomialBound F q):
    NaturalPolynomialBound F (fun x=> a2 (B x) (q x)):=by
  have hN:=hB.mul hB
  have hw:=hN.xE
  unfold a2 ay qubits
  with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
lemma Ad (hF:∀ x,1 ≤ F x)
    (hB:NaturalPolynomialBound F B) (hq:NaturalPolynomialBound F q) (hr:NaturalPolynomialBound F r):
    NaturalPolynomialBound F (fun x=> fF (B x) (q x) (r x)):=by
  have hN:=hB.mul hB
  have hlog:=hN.xE
  have hw:NaturalPolynomialBound F (fun x=> ay (B x)):=by
    unfold ay qubits
    with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
  have hW:=ym hF hB hq
  have hprep:=zo hF hB hr
  have hword:=wL hF hw
  have adI:NaturalPolynomialBound F (fun x=> qu (ay (B x)) (q x)):=by
    unfold qu lr
    with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
  have aes:NaturalPolynomialBound F (fun x=> qt (ay (B x))):=by
    unfold qt
    with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
  have htransfer:NaturalPolynomialBound F (fun x=> eP (ay (B x)) (q x)):=by
    unfold eP
    with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
  unfold fF uF tf
  with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
end
section
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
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
lemma F_ {lam nu:YoungDiagram} (h:Zaw lam nu)
    (i:ℕ) (hi:lam.rowLen i < nu.rowLen i):
    lam ≤ cD nu (i,nu.rowLen i-1) (bj h i hi):=by
  intro c hc
  exact Finset.mem_erase.mpr ⟨fun he=> horizontalStrip_row_corner_not_mem h i hi (he ▸ hc),h.1 hc⟩
lemma Pg {lam nu:YoungDiagram} (h:Zaw lam nu)
    (i:ℕ) (hi:lam.rowLen i < nu.rowLen i):
    Zaw lam (cD nu (i,nu.rowLen i-1) (bj h i hi)):=by
  refine ⟨F_ h i hi,?_⟩
  intro a ha hna b hb hnb hab
  exact h.2 a (Finset.mem_erase.mp ha).2 hna b (Finset.mem_erase.mp hb).2 hnb hab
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
lemma YY (s x:ℤ) (y:WithTop ℤ)
    (hs:¬((s:WithTop ℤ) ≤ (x:WithTop ℤ) ∧ (s:WithTop ℤ) < y))
    (hd:(x:WithTop ℤ)+1 < y):x < s:=by
  by_contra hh
  have hle:s ≤ x:=le_of_not_gt hh
  have ace:(s:WithTop ℤ) ≤ (x:WithTop ℤ):=by exact_mod_cast hle
  have hxx:(x:WithTop ℤ) ≤ (x:WithTop ℤ)+1:=by exact_mod_cast (show x ≤ x+1 by omega)
  exact hs ⟨ace,ace.trans_lt (hxx.trans_lt hd)⟩
lemma ZA (s y:ℤ) (x:WithTop ℤ)
    (hs:¬((s:WithTop ℤ) ≤ x ∧ (s:WithTop ℤ) < (y:WithTop ℤ)))
    (hd:¬x+1 < (y:WithTop ℤ)):y ≤ s:=by
  by_contra hh
  have hsy:s < y:=lt_of_not_ge hh
  have adP:(s:WithTop ℤ) < (y:WithTop ℤ):=by exact_mod_cast hsy
  have hxs:x < (s:WithTop ℤ):=lt_of_not_ge (fun h=>hs ⟨h,adP⟩)
  have hx:x≠⊤:=ne_top_of_lt hxs
  lift x to ℤ using hx
  have aep:x < s:=by exact_mod_cast hxs
  apply hd
  exact_mod_cast (show x+1 < y by omega)
lemma Lj {B:ℕ} (grid:HookGrid B → Bool) (state:JTState B):
    DetailedStepResult grid state (jtStep grid state):=by
  unfold jtStep
  dsimp only
  split_ifs with hs hdir
  · exact .fixed
  · cases hr:rightCell state.2 with
    | none=>exact .fixed
    | some d=>
      dsimp only
      cases hg:grid d with
      | false=>simp only [cond_false];exact .fixed
      | true=>
        simp only [cond_true]
        have hsmall:state.1 d < state.1 state.2:=by
          apply YY _ _ _
          · simpa only [hr,neighbor,hg,cond_true] using hs
          · simpa only [hr,neighbor,hg,cond_true] using hdir
        exact .right d hr hg hsmall hdir
  · cases hd:downCell state.2 with
    | none=>exact .fixed
    | some d=>
      dsimp only
      cases hg:grid d with
      | false=>simp only [cond_false];exact .fixed
      | true=>
        simp only [cond_true]
        have hsmall:state.1 d ≤ state.1 state.2:=by
          apply ZA _ _ _
          · simpa only [hd,neighbor,hg,cond_true] using hs
          · simpa only [hd,neighbor,hg,cond_true] using hdir
        exact .down d hd hg hsmall hdir
end HookContent
end
section
namespace HookContent
lemma Z3 {B:ℕ} (grid:HookGrid B → Bool) (state:JTState B) (b:ℤ)
    (hp:grid state.2=true) (hb:∀ c,grid c=true → state.1 c ≤ b):
    ∀ c,grid c=true → (jtStep grid state).1 c ≤ b:=by
  have hout:=Lj grid state
  generalize he:jtStep grid state=out at hout ⊢
  cases hout with
  | fixed=>exact hb
  | right d hd hg hsmall aar=>
    dsimp only
    intro c hc
    by_cases hcd:c=d
    · subst c
      rw [ZaK]
      exact hb state.2 hp
    · rw [Zax hcd]
      by_cases hcs:c=state.2
      · subst c
        rw [ZaK]
        have hh:=hb state.2 hp
        omega
      · rw [Zax hcs]
        exact hb c hc
  | down d hd hg hsmall aar=>
    dsimp only
    intro c hc
    by_cases hcd:c=d
    · subst c
      rw [ZaK]
      exact hb state.2 hp
    · rw [Zax hcd]
      by_cases hcs:c=state.2
      · subst c
        rw [ZaK]
        have hh:=hb d hg
        omega
      · rw [Zax hcs]
        exact hb c hc
lemma WQ {B:ℕ} (grid:HookGrid B → Bool) (state:JTState B)
    (hp:grid state.2=true) (hb:∀ c,grid c=true → 1 ≤ shiftedFilling state.1 c):
    ∀ c,grid c=true → 1 ≤ shiftedFilling (jtStep grid state).1 c:=by
  have hout:=Lj grid state
  generalize he:jtStep grid state=out at hout ⊢
  cases hout with
  | fixed=>exact hb
  | right d hd hg hsmall aar=>
    dsimp only
    intro c hc
    by_cases hcd:c=d
    · subst c
      dsimp only [shiftedFilling]
      rw [ZaK]
      have hh:=hb state.2 hp
      have hcontent:=SP hd
      dsimp only [shiftedFilling] at hh
      omega
    · by_cases hcs:c=state.2
      · subst c
        rw [(Yy state.1 hd).1]
        exact hb d hg
      · dsimp only [shiftedFilling]
        rw [Zax hcd,Zax hcs]
        exact hb c hc
  | down d hd hg hsmall aar=>
    dsimp only
    intro c hc
    by_cases hcd:c=d
    · subst c
      dsimp only [shiftedFilling]
      rw [ZaK]
      have hh:=hb d hg
      dsimp only [shiftedFilling] at hh
      omega
    · by_cases hcs:c=state.2
      · subst c
        rw [(Y_ state.1 hd).1]
        exact hb d hg
      · dsimp only [shiftedFilling]
        rw [Zax hcd,Zax hcs]
        exact hb c hc
lemma QZ {B:ℕ} (grid:HookGrid B → Bool) (state:JTState B) (b:ℤ)
    (hp:grid state.2=true) (hb:eS grid b state.1):eS grid b (jtStep grid state).1:=
  ⟨Z3 grid state b hp hb.1,WQ grid state hp hb.2⟩
lemma YE {B:ℕ} (grid:HookGrid B → Bool) (T:Filling B) (start:HookGrid B) (b:ℤ)
    (hp:grid start=true) (hb:eS grid b T):eS grid b (jtRun grid T start).1:=by
  have hi:∀ n:ℕ,grid (((jtStep grid)^[n]) (T,start)).2=true ∧
      eS grid b (((jtStep grid)^[n]) (T,start)).1:=by
    intro n
    induction n with
    | zero=>exact ⟨hp,hb⟩
    | succ n ih=>
      rw [Zfv]
      exact ⟨Xk grid _ ih.1,QZ grid _ b ih.1 ih.2⟩
  exact (hi (2*B)).2
end HookContent
end
section
namespace HookContent
lemma x_ {B:ℕ} (grid:HookGrid B → Bool) (b:ℕ) (C:Filling B):
    IsContentTabloid grid b C ↔ eS grid (b:ℤ) C:=by
  constructor
  · intro h
    refine ⟨fun c hc=>(h c hc).2,?_⟩
    intro c hc
    have hh:=(h c hc).1
    dsimp only [shiftedFilling,cellContent]
    omega
  · intro h c hc
    refine ⟨?_,h.1 c hc⟩
    have hh:=h.2 c hc
    dsimp only [shiftedFilling,cellContent] at hh
    omega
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
end
section
set_option maxHeartbeats 1000000
open Matrix
open scoped Matrix ComplexConjugate
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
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
end
section
end
section
set_option maxHeartbeats 1000000
open Matrix
open scoped Matrix ComplexConjugate
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
end
section
open Matrix
open scoped Matrix ComplexConjugate
end
section
set_option maxHeartbeats 1000000
open Matrix
open scoped Matrix ComplexConjugate
end
section
set_option maxHeartbeats 1000000
open Matrix
open scoped Matrix ComplexConjugate
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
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
set_option maxHeartbeats 1000000
open Matrix
open scoped Matrix ComplexConjugate
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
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
end
section
lemma yf {C T H:Type} [Fintype C] [Fintype T] [Fintype H]
    [Nonempty C] (e:C ≃ T×H) (f:T → ℂ):
    (Zaa C:ℂ)⁻¹*(∑ c:C,f (e c).1)=
      (Zaa T:ℂ)⁻¹*(∑ t:T,f t):=by
  have adD:Nonempty (T×H):=Nonempty.map e inferInstance
  letI:Nonempty T:=Nonempty.map ZaU adD
  letI:Nonempty H:=Nonempty.map Zbb adD
  have hc:Zaa C=Zaa T*Zaa H:=by
    simpa only [ZaL] using ZcF e
  have hs:(∑ c:C,f (e c).1)=(Zaa H:ℂ)*(∑ t:T,f t):=by
    rw [e.sum_comp (fun p:T×H=>f p.1),Zbx]
    simp only [Zci,ZbY,nsmul_eq_mul]
    rw [ZaM]
  rw [hc,hs,Zdn]
  have hT:(Zaa T:ℂ)≠0:=Nat.cast_ne_zero.mpr ZdK
  have hH:(Zaa H:ℂ)≠0:=Nat.cast_ne_zero.mpr ZdK
  field_simp
end
section
namespace HookContent
lemma Q6 {B:ℕ} (grid:HookGrid B → Bool) (b:ℕ) (T:Filling B)
    (hb:eS grid (b:ℤ) T) (c:HookGrid B) (hc:grid c=true):
    2≤T c+(B:ℤ) ∧ T c+(B:ℤ)≤((b+B:ℕ):ℤ):=by
  have hlo:=hb.2 c hc
  have hhi:=hb.1 c hc
  have hcol:=c.2.isLt
  dsimp only [shiftedFilling,cellContent] at hlo
  constructor <;> push_cast <;> omega
lemma xw {B:ℕ} (grid:HookGrid B → Bool) (b:ℕ) (T:Filling B)
    (hb:eS grid (b:ℤ) T) (c:HookGrid B) (hc:grid c=true):
    (cH T c:ℤ)=T c+(B:ℤ):=by
  exact Zgc (by have hh:=Q6 grid b T hb c hc;omega)
lemma z8 {B:ℕ} (grid:HookGrid B → Bool) (b:ℕ) (T:Filling B)
    (hb:eS grid (b:ℤ) T) (c:HookGrid B) (hc:grid c=true):
    2≤cH T c ∧ cH T c≤b+B:=by
  have hh:=Q6 grid b T hb c hc
  have he:=xw grid b T hb c hc
  constructor <;> omega
lemma WM {B:ℕ} (grid:HookGrid B → Bool) (b:ℕ) (T:Filling B)
    (hb:eS grid (b:ℤ) T) (c d:HookGrid B) (hc:grid c=true) (hd:grid d=true):
    cH T c≤cH T d ↔ T c≤T d:=by
  have hec:=xw grid b T hb c hc
  have hed:=xw grid b T hb d hd
  omega
lemma WL {B:ℕ} (grid:HookGrid B → Bool) (b:ℕ) (T:Filling B)
    (hb:eS grid (b:ℤ) T) (c d:HookGrid B) (hc:grid c=true) (hd:grid d=true):
    cH T c<cH T d ↔ T c<T d:=by
  have hec:=xw grid b T hb c hc
  have hed:=xw grid b T hb d hd
  omega
lemma RH {B:ℕ} (grid:HookGrid B → Bool) (b:ℕ) (T:Filling B)
    (hb:eS grid (b:ℤ) T) (c d:HookGrid B) (hc:grid c=true) (hd:grid d=true):
    cH T c+1<cH T d ↔ T c+1<T d:=by
  have hec:=xw grid b T hb c hc
  have hed:=xw grid b T hb d hd
  omega
lemma z7 {B:ℕ} (T:Filling B) (c:HookGrid B) (v:ℤ):
    cH (Zag T c v)=Zag (cH T) c ((v+(B:ℤ)).toNat):=by
  funext d
  by_cases hd:d=c
  · subst d
    simp only [cH,ZaK]
  · simp only [cH,Zax hd]
end HookContent
end
section
namespace HookContent
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma X6 {B:ℕ} (grid:HookGrid B → Bool) (b:ℕ) (T:Filling B)
    (hb:eS grid (b:ℤ) T) (c:HookGrid B) (hc:grid c=true) (o:Option (HookGrid B)):
    ((cH T c:WithTop ℕ)≤du grid (cH T) o) ↔
      ((T c:WithTop ℤ)≤neighbor grid T o):=by
  cases o with
  | none=>simp [du,neighbor]
  | some d=>
    cases hd:grid d with
    | false=>simp [du,neighbor,hd]
    | true=>
      simpa [du,neighbor,hd] using WM grid b T hb c d hc hd
lemma X5 {B:ℕ} (grid:HookGrid B → Bool) (b:ℕ) (T:Filling B)
    (hb:eS grid (b:ℤ) T) (c:HookGrid B) (hc:grid c=true) (o:Option (HookGrid B)):
    ((cH T c:WithTop ℕ)<du grid (cH T) o) ↔
      ((T c:WithTop ℤ)<neighbor grid T o):=by
  cases o with
  | none=>simp [du,neighbor]
  | some d=>
    cases hd:grid d with
    | false=>simp [du,neighbor,hd]
    | true=>
      simpa [du,neighbor,hd] using WL grid b T hb c d hc hd
lemma UZ {B:ℕ} (grid:HookGrid B → Bool) (b:ℕ) (T:Filling B)
    (hb:eS grid (b:ℤ) T) (o p:Option (HookGrid B)):
    du grid (cH T) o+1<du grid (cH T) p ↔
      neighbor grid T o+1<neighbor grid T p:=by
  cases o with
  | none=>simp [du,neighbor]
  | some c=>
    cases hc:grid c with
    | false=>simp [du,neighbor,hc]
    | true=>
      cases p with
      | none=>simp [du,neighbor,hc]
      | some d=>
        cases hd:grid d with
        | false=>simp [du,neighbor,hc,hd]
        | true=>
          simp only [du,neighbor,hc,hd,cond_true]
          exact_mod_cast RH grid b T hb c d hc hd
end HookContent
end
section
namespace BooleanPrograms
attribute [-simp] bool_false bool_true
lemma VN {q:ℕ} (a b:Fin q → Bool):
    tJ a b=true ↔ af a+1<af b:=by
  unfold tJ
  rw [Bool.and_eq_true,xb,Bool.not_eq_true']
  simp only [Bool.eq_false_iff,ne_eq,PJ]
  have ha:=cX a
  have hb:=cX b
  have aaG:∀ r:ℕ,af (fun _:Fin r=>false)=0:=by
    intro r
    induction r with
    | zero=>rfl
    | succ r ih=>simp only [af,Zbf,if_false,ZbC,ih]
  have hzero:=aaG q
  rw [FZ,hzero]
  simp only [ZbG,jD,if_true]
  constructor
  · rintro ⟨hlt,hne⟩
    have hfit:af a+1<2^q:=by omega
    rw [Zbj hfit] at hne
    omega
  · intro hlt
    refine ⟨by omega,?_⟩
    have hfit:af a+1<2^q:=by omega
    rw [Zbj hfit]
    omega
end BooleanPrograms
end
section
namespace HookContent
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma Xl {B q:ℕ} (x:bG B q → Bool) (c:HookGrid B):
    uP x c=true ↔
      (cI x c:WithTop ℕ)≤du (eU x) (cI x) (rightCell c) ∧
      (cI x c:WithTop ℕ)<du (eU x) (cI x) (downCell c):=by
  have hr:(match rightCell c with
      | none=>true
      | some r=>!frameGrid x r || !(kS (jw x r) (jw x c)))=true ↔
      (cI x c:WithTop ℕ)≤du (eU x) (cI x) (rightCell c):=by
    cases r:rightCell c with
    | none=>simp [du]
    | some d=>
      cases hd:eU x d <;>
        simp [du,hd,Bool.eq_false_iff,xb,cI]
  have hd:(match downCell c with
      | none=>true
      | some d=>!frameGrid x d || kS (jw x c) (jw x d))=true ↔
      (cI x c:WithTop ℕ)<du (eU x) (cI x) (downCell c):=by
    cases r:downCell c with
    | none=>simp [du]
    | some d=>
      cases hd:eU x d <;> simp [du,hd,xb,cI]
  unfold uP
  rw [Bool.and_eq_true]
  exact and_congr hr hd
lemma TM {B q:ℕ} (x:bG B q → Bool) (c:HookGrid B):
    qK x c=true ↔
      du (eU x) (cI x) (rightCell c)+1<
        du (eU x) (cI x) (downCell c):=by
  unfold qK
  cases hr:rightCell c with
  | none=>simp [du]
  | some r=>
    cases hgr:eU x r with
    | false=>simp [du,hgr]
    | true=>
      cases hd:downCell c with
      | none=>simp [du,hgr]
      | some d=>
        cases hgd:eU x d with
        | false=>simp [du,hgr,hgd]
        | true=>
          simp only [hgr,hgd,Bool.true_and,Bool.not_true,Bool.false_or,du,cond_true]
          exact_mod_cast VN (jw x r) (jw x d)
end HookContent
end
section
namespace HookContent
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma XE {q:ℕ} (a:Fin q → Bool):
    af (vl a)=(af a+1)%2^q:=by
  have hz:∀ r:ℕ,af (fun _:Fin r=>false)=0:=by
    intro r
    induction r with
    | zero=>rfl
    | succ r ih=>simp only [af,Zbf,if_false,ZbC,ih]
  rw [vl,FZ,hz]
  simp only [ZbG,jD,if_true]
lemma XM {q:ℕ} (a:Fin q → Bool) (ha:1≤af a):
    af (vm a)=af a-1:=by
  have hq:0<q:=by
    by_contra hh
    have h0:q=0:=by omega
    subst q
    change 1≤0 at ha
    omega
  have hpow:1<2^q:=ZeQ (by omega)
  rw [vm,DY,bL hpow,if_pos ha]
lemma XU {B q:ℕ} (inc:Bool) (x:bG B q → Bool) (c d:HookGrid B):
    eU (q_ inc x c d)=eU x:=rfl
lemma ZC {B q:ℕ} (inc:Bool) (x:bG B q → Bool) (c d a:HookGrid B):
    jw (q_ inc x c d) a=
      if a=d then jw x c else if a=c then
        (bif inc then vl (jw x d) else vm (jw x d))
      else jw x a:=by
  funext j
  unfold jw q_
  dsimp only
  split_ifs <;> rfl
lemma UE {B q:ℕ} (inc:Bool) (x:bG B q → Bool) (c d:HookGrid B)
    (hn:c≠d) (ad5:inc=true → cI x d+1<2^q) (adI:inc=false → 1≤cI x d):
    cI (q_ inc x c d)=
      Zag (Zag (cI x) c
        (bif inc then cI x d+1 else cI x d-1)) d (cI x c):=by
  funext a
  unfold cI
  rw [ZC]
  by_cases had:a=d
  · subst a
    rw [if_pos rfl,ZaK]
  · rw [if_neg had,Zax had]
    by_cases hac:a=c
    · subst a
      rw [if_pos rfl,ZaK]
      cases hi:inc with
      | false=>
        simp only [cond_false]
        exact XM _ (adI hi)
      | true=>
        simp only [cond_true]
        rw [XE]
        exact Zbj (ad5 hi)
    · rw [if_neg hac,Zax hac]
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
lemma Yr {B q:ℕ} (x:bG B q → Bool) (c:HookGrid B)
    (hh:∀ a:HookGrid B,vR x a=decide (a=c)):qP x=lH c x:=by
  funext j
  unfold qP
  rw [Zbw c]
  · rw [hh c,decide_eq_true rfl]
    change (1:Bool)*lH c x j=lH c x j
    rw [one_mul]
  · intro a ha han
    rw [hh a,decide_eq_false han]
    exact zero_mul _
  · intro h
    exact (h (Zat c)).elim
lemma ZD (B q:ℕ):Zaa (bG B q)=B*B*(q+2):=by
  simp only [bG,HookGrid,Zck,ZaL,Zan]
  ring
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
lemma Xy {B:ℕ} (grid:HookGrid B → Bool) (state:HCState B) (start:HookGrid B):
    (processCell grid state start).1=ox grid state.1 start:=by
  unfold processCell ox
  cases grid start <;> rfl
lemma Tr {B:ℕ} (grid:HookGrid B → Bool) (cells:List (HookGrid B)) (state:HCState B):
    (cells.foldl (processCell grid) state).1=cells.foldl (ox grid) state.1:=by
  induction cells generalizing state with
  | nil=>rfl
  | cons c cs ih=>rw [ZcL,ZcL,ih,Xy]
lemma TJ {B:ℕ} (grid:HookGrid B → Bool) (C:Filling B):
    (algorithm grid C).1=p6 grid C:=Tr grid (gridOrder B) (C,fun _=>0)
lemma KS {nu:YoungDiagram} {b B:ℕ} (C:ContentTabloid nu b):
    ∀ c:HookGrid B,(c.1.val,c.2.val)∈nu →
      1≤p6 (diagramHookGrid B nu) (extendContent C) c ∧
      p6 (diagramHookGrid B nu) (extendContent C) c≤(b:ℤ):=by
  rw [← TJ]
  exact forward_output_bounds C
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
lemma PO:
    NaturalPolynomialBound (fun x:ℕ×ℕ=>x.1+x.2+2) (fun x=>qI x.1 x.2):=by
  have hbase:∀ x:ℕ×ℕ,1≤x.1+x.2+2:=fun x=>by omega
  have hfirst:NaturalPolynomialBound (fun x:ℕ×ℕ=>x.1+x.2+2) ZaU:=
    (NaturalPolynomialBound.base _).mono (fun x=>by omega)
  have hsecond:NaturalPolynomialBound (fun x:ℕ×ℕ=>x.1+x.2+2) Zbb:=
    (NaturalPolynomialBound.base _).mono (fun x=>by omega)
  unfold qI vy v_ vi iK
  simp only [ZD]
  with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
end HookContent
end
section
namespace HookContent
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma WN (s x:ℕ) (y:WithTop ℕ)
    (hs:¬((s:WithTop ℕ)≤(x:WithTop ℕ) ∧ (s:WithTop ℕ)<y))
    (hd:(x:WithTop ℕ)+1<y):x<s:=by
  by_contra hh
  have hle:s≤x:=le_of_not_gt hh
  have ace:(s:WithTop ℕ)≤(x:WithTop ℕ):=by exact_mod_cast hle
  have hxx:(x:WithTop ℕ)≤(x:WithTop ℕ)+1:=by exact_mod_cast (show x≤x+1 by omega)
  exact hs ⟨ace,ace.trans_lt (hxx.trans_lt hd)⟩
lemma VD {B q:ℕ} (x:bG B q → Bool) (c:HookGrid B)
    (hpos:∀ d:HookGrid B,eU x d=true → 1≤cI x d)
    (hh:∀ a:HookGrid B,vR x a=decide (a=c)):
    eU (lH c x)=eU x ∧
    cI (lH c x)=(tZ (eU x) (cI x,c)).1 ∧
    (∀ a:HookGrid B,vR (lH c x) a=
      decide (a=(tZ (eU x) (cI x,c)).2)):=by
  have hs:=Xl x c
  have hd:=TM x c
  unfold lH tZ
  dsimp only
  simp only [← hs,← hd]
  by_cases hstop:uP x c=true
  · simp only [if_pos hstop]
    exact ⟨by first | rfl | trivial,by first | rfl | trivial,hh⟩
  · simp only [if_neg hstop]
    by_cases hdir:qK x c=true
    · simp only [if_pos hdir]
      cases hr:rightCell c with
      | none=>exact ⟨rfl,rfl,hh⟩
      | some d=>
        dsimp only
        by_cases hg:eU x d=true
        · simp only [hg,cond_true]
          have hsmall:cI x d<cI x c:=by
            apply WN _ _ _
            · intro he
              apply hstop
              apply hs.mpr
              simpa only [hr,du,hg,cond_true] using he
            · have he:=hd.mp hdir
              simpa only [hr,du,hg,cond_true] using he
          have hfit:cI x d+1<2^q:=by
            have hc:=cX (jw x c)
            change cI x c<2^q at hc
            omega
          refine ⟨XU true x c d,?_,fun _=>rfl⟩
          exact UE true x c d (YS hr) (fun _=>hfit) (by intro h;cases h)
        · have hgf:eU x d=false:=Bool.eq_false_iff.mpr hg
          simp only [hgf,cond_false]
          exact ⟨by first | rfl | trivial,by first | rfl | trivial,hh⟩
    · simp only [if_neg hdir]
      cases hu:downCell c with
      | none=>exact ⟨rfl,rfl,hh⟩
      | some d=>
        dsimp only
        by_cases hg:eU x d=true
        · simp only [hg,cond_true]
          refine ⟨XU false x c d,?_,fun _=>rfl⟩
          exact UE false x c d (ZB hu) (by intro h;cases h) (fun _=>hpos d hg)
        · have hgf:eU x d=false:=Bool.eq_false_iff.mpr hg
          simp only [hgf,cond_false]
          exact ⟨by first | rfl | trivial,by first | rfl | trivial,hh⟩
end HookContent
end
section
namespace HookContent
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma ZR {B:ℕ} (grid:HookGrid B → Bool) (b:ℕ) (state:JTState B)
    (hb:eS grid (b:ℤ) state.1) (hc:grid state.2=true):
    uW (jtStep grid state)=tZ grid (uW state):=by
  have hstop:=and_congr (X6 grid b state.1 hb state.2 hc (rightCell state.2))
    (X5 grid b state.1 hb state.2 hc (downCell state.2))
  have hdir:=UZ grid b state.1 hb (rightCell state.2) (downCell state.2)
  unfold jtStep tZ uW
  try dsimp only
  simp only [hstop,hdir]
  split_ifs with hs hd
  · rfl
  · cases hr:rightCell state.2 with
    | none=>rfl
    | some d=>
      try dsimp only
      cases hg:grid d with
      | false=>rfl
      | true=>
        simp only [cond_true]
        try dsimp only
        rw [z7,z7]
        have hv:(state.1 d+1+(B:ℤ)).toNat=cH state.1 d+1:=by
          have he:=xw grid b state.1 hb d hg
          have hh:=z8 grid b state.1 hb d hg
          omega
        rw [hv]
        rfl
  · cases hr:downCell state.2 with
    | none=>rfl
    | some d=>
      try dsimp only
      cases hg:grid d with
      | false=>rfl
      | true=>
        simp only [cond_true]
        try dsimp only
        rw [z7,z7]
        have hv:(state.1 d-1+(B:ℤ)).toNat=cH state.1 d-1:=by
          have he:=xw grid b state.1 hb d hg
          have hh:=z8 grid b state.1 hb d hg
          omega
        rw [hv]
        rfl
end HookContent
end
section
namespace HookContent
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma wordJTStep_encodes {B q:ℕ} (grid:HookGrid B → Bool) (b:ℕ) (state:JTState B)
    (x:bG B q → Bool) (hb:eS grid (b:ℤ) state.1) (hc:grid state.2=true)
    (he:ow grid state x):ow grid (jtStep grid state) (qP x):=by
  have hpos:∀ d:HookGrid B,eU x d=true → 1≤cI x d:=by
    intro d hd
    rw [he.1] at hd
    rw [he.2.1]
    exact (show 1≤2 by decide).trans (z8 grid b state.1 hb d hd).1
  have hword:=Yr x state.2 he.2.2
  have hout:=VD x state.2 hpos he.2.2
  have acB:tZ (eU x) (cI x,state.2)=uW (jtStep grid state):=by
    rw [he.1,he.2.1]
    exact (ZR grid b state hb hc).symm
  unfold ow
  rw [hword]
  refine ⟨hout.1.trans he.1,hout.2.1.trans (congrArg ZaU acB),?_⟩
  intro a
  exact (hout.2.2 a).trans (congrArg (fun s:NatJTState B=>decide (a=s.2)) acB)
lemma PQ {B q:ℕ} (grid:HookGrid B → Bool) (b:ℕ) (state:JTState B)
    (x:bG B q → Bool) (hb:eS grid (b:ℤ) state.1) (hc:grid state.2=true)
    (he:ow grid state x):
    ∀ t:ℕ,ow grid ((jtStep grid)^[t] state) (qP^[t] x):=by
  have hi:∀ t:ℕ,eS grid (b:ℤ) ((jtStep grid)^[t] state).1 ∧
      grid ((jtStep grid)^[t] state).2=true ∧
      ow grid ((jtStep grid)^[t] state) (qP^[t] x):=by
    intro t
    induction t with
    | zero=>exact ⟨hb,hc,he⟩
    | succ t ih=>
      rw [Zfv (jtStep grid),Zfv qP]
      exact ⟨QZ grid _ (b:ℤ) ih.2.1 ih.1,Xk grid _ ih.2.1,
        wordJTStep_encodes grid b _ _ ih.1 ih.2.1 ih.2.2⟩
  exact fun t=>(hi t).2.2
end HookContent
end
section
namespace HookContent
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma TR {B:ℕ} (grid:HookGrid B → Bool) (b:ℕ) (T:Filling B) (start:HookGrid B)
    (hb:eS grid (b:ℤ) T):eS grid (b:ℤ) (ox grid T start):=by
  unfold ox
  cases hs:grid start with
  | false=>exact hb
  | true=>exact YE grid T start (b:ℤ) hs hb
end HookContent
end
section
namespace HookContent
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma VC {B q:ℕ} (grid:HookGrid B → Bool) (T:Filling B) (c:HookGrid B)
    (x:bG B q → Bool) (he:gq grid T x):
    ow grid (T,c) (tH c x):=by
  refine ⟨?_,?_,fun _=>rfl⟩
  · change eU x=grid
    exact he.1
  · change cI x=cH T
    exact he.2
lemma TL {B q:ℕ} (grid:HookGrid B → Bool) (b:ℕ) (T:Filling B) (c:HookGrid B)
    (x:bG B q → Bool) (hb:eS grid (b:ℤ) T) (he:gq grid T x):
    gq grid (ox grid T c) (qJ c x):=by
  unfold qJ
  rw [congrFun he.1 c]
  cases hc:grid c with
  | false=>
    simpa only [Zbf,if_false,ox,hc,cond_false] using he
  | true=>
    have hj:=PQ grid b (T,c) (tH c x) hb hc
      (VC grid T c x he) (2*B)
    have hout:gq grid (((jtStep grid)^[2*B]) (T,c)).1
        ((qP^[2*B]) (tH c x)):=⟨hj.1,hj.2.1⟩
    simpa only [if_true,ox,hc,cond_true,jtRun] using hout
lemma wordTableau_fold_encodes {B q:ℕ} (grid:HookGrid B → Bool) (b:ℕ) (cells:List (HookGrid B))
    (T:Filling B) (x:bG B q → Bool) (hb:eS grid (b:ℤ) T)
    (he:gq grid T x):
    gq grid (cells.foldl (ox grid) T)
      (cells.foldl (fun z c=>qJ c z) x):=by
  induction cells generalizing T x with
  | nil=>exact he
  | cons c cs ih=>
    rw [ZcL,ZcL]
    exact ih _ _ (TR grid b T c hb) (TL grid b T c x hb he)
lemma BM {B q:ℕ} (grid:HookGrid B → Bool) (b:ℕ) (T:Filling B)
    (x:bG B q → Bool) (hb:eS grid (b:ℤ) T) (he:gq grid T x):
    gq grid (p6 grid T) (pD x):=
  wordTableau_fold_encodes grid b (gridOrder B) T x hb he
end HookContent
end
section
namespace HookContent
open BooleanPrograms
lemma JC {nu:YoungDiagram} {b B q:ℕ} (hfit:b+B<2^q) (C:ContentTabloid nu b):
    cI (na (B:=B) q C)=cH (extendContent C):=by
  funext c
  change af (au q (cH (extendContent C) c))=cH (extendContent C) c
  apply bL
  by_cases hc:(c.1.val,c.2.val)∈nu
  · have hb:=extendContent_bounds (B:=B) C
    have hE:=(x_ _ _ _).mp hb
    have hg:diagramHookGrid B nu c=true:=decide_eq_true hc
    exact ((z8 _ b _ hE c hg).2).trans_lt hfit
  · change (c.1.val,c.2.val)∉nu.cells at hc
    have ht:extendContent (B:=B) C c=0:=by unfold extendContent;rw [dif_neg hc]
    simp only [cH,ht,zero_add,Int.toNat_natCast]
    omega
end HookContent
end
section
namespace HookContent
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma Ra {nu:YoungDiagram} {b B q:ℕ} (hB:nu.cells.card≤B)
    (hb:1≤b) (hfit:b+B<2^q) (C:ContentTabloid nu b) (c:nu.cells):
    af (fun j=>pj (na (B:=B) q C) (diagramCellGrid hB c,j))=
      (boundedSemistandardCells (forward hB C).1 c).val:=by
  let grid:=diagramHookGrid B nu
  let T:=extendContent (B:=B) C
  let x0:=na (B:=B) q C
  let x:=pD x0
  let U:=p6 grid T
  let d:=diagramCellGrid hB c
  have hE:eS grid (b:ℤ) T:=
    (x_ _ _ _).mp (extendContent_bounds C)
  have hx0:gq grid T x0:=⟨rfl,JC hfit C⟩
  have hx:gq grid U x:=BM grid b T x0 hE hx0
  have hgd:grid d=true:=decide_eq_true c.property
  have hbound:1≤U d ∧ U d≤(b:ℤ):=KS C d c.property
  have hcast:(cH U d:ℤ)=U d+(B:ℤ):=
    Zgc (by omega)
  have hge:B+1≤cI x d:=by
    rw [hx.2]
    omega
  have hconst:B+1<2^q:=by omega
  have hf:=congrArg (fun f:nu.cells → Fin b=>(f c).val) (forward_tableau_cells hB C)
  change _=(gridTableauLabels hB (algorithm grid T).1 (forward_output_bounds C) c).val at hf
  rw [hf]
  change af (l_ x d)=((algorithm grid T).1 d-1).toNat
  rw [TJ]
  change af (l_ x d)=(U d-1).toNat
  unfold l_
  have hg:eU x d=true:=by rw [hx.1];exact hgd
  change B+1≤af (jw x d) at hge
  rw [if_pos hg,DY,bL hconst,if_pos hge]
  change cI x d-(B+1)=(U d-1).toNat
  rw [hx.2]
  have hout:((U d-1).toNat:ℤ)=U d-1:=Zgc (by omega)
  omega
end HookContent
end
section
namespace HookContent
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma LS {nu:YoungDiagram} {b B q:ℕ} (hB:nu.cells.card≤B)
    (hb:1≤b) (hfit:b+B<2^q) (C:ContentTabloid nu b):
    pj (na (B:=B) q C)=oV (B:=B) q (forward hB C).1:=by
  have hE:eS (diagramHookGrid B nu) (b:ℤ) (extendContent C):=
    (x_ _ _ _).mp (extendContent_bounds C)
  have he:gq (diagramHookGrid B nu) (extendContent C) (na (B:=B) q C):=
    ⟨rfl,JC hfit C⟩
  have hout:=BM (diagramHookGrid B nu) b (extendContent C) _ hE he
  funext j
  obtain ⟨d,t⟩:=j
  unfold oV
  by_cases hd:(d.1.val,d.2.val)∈nu.cells
  · rw [dif_pos hd]
    let c:nu.cells:=⟨(d.1.val,d.2.val),hd⟩
    have hcd:diagramCellGrid hB c=d:=ZaA (Zak rfl) (Zak rfl)
    have hv:=Ra hB hb hfit C c
    rw [hcd] at hv
    rw [← k1 (fun j=>pj (na (B:=B) q C) (d,j)) t,hv]
  · rw [dif_neg hd]
    have hg:eU (pD (na (B:=B) q C)) d=false:=by
      rw [hout.1]
      exact decide_eq_false hd
    unfold pj l_
    rw [if_neg (by rw [hg];decide)]
    simp only [au,Nat.zero_testBit]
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
lemma zW {I J K:Type} [Fintype I] [Fintype J] [Fintype K]
    (f:(I → Bool) → J → Bool) (x:dR I J K → Bool):
    qe (K:=K) f (aI (Zaf (dR I J K)) x)=
      aI (Zaf (dR I J K)) (q5 f x):=by
  apply (aI (Zaf (dR I J K))).symm.injective
  rw [Zah]
  funext w
  change bO tR rF (iZ f)
    (fun i=>x ((Zaf (dR I J K)).symm i)) (Zaf _ w)=q5 f x w
  have hread:(fun k=>x ((Zaf (dR I J K)).symm
      (tR (I:=I) (J:=J) (K:=K) k)))=
      (fun k=>x (.inl ((Zaf I).symm k))):=by
    funext k
    simp only [tR,Zah]
  unfold bO
  rw [hread]
  cases w with
  | inl i=>simp only [rF,Zah,q5]
  | inr w=>cases w with
    | inl j=>simp only [rF,Zah,iZ,q5]
    | inr k=>simp only [rF,Zah,q5]
end
section
lemma Yz {I:Type} [Fintype I] (p:I → Prop):
    (∏ i:I,if p i then (1:ℝ) else 0)=if ∀ i,p i then 1 else 0:=by
  by_cases h:∀ i,p i
  · simp only [if_pos (h _),Finset.prod_const_one,if_pos h]
  · rw [if_neg h]
    push Not at h
    obtain ⟨i,hi⟩:=h
    exact Finset.prod_eq_zero (Zat i) (if_neg hi)
lemma W6 {I:Type} [Fintype I] {A B:I → Type} [∀ i,Fintype (A i)]
    (f:∀ i,A i → B i) (b:∀ i,B i):
    f7 (fun a:∀ i,A i=>fun i=>f i (a i)) b=∏ i:I,f7 (f i) (b i):=by
  unfold f7
  rw [Fintype.card_pi,Nat.cast_prod,← Finset.prod_inv_distrib,Finset.prod_mul_distrib]
  congr 1
  rw [Fintype.prod_sum]
  apply Zaj rfl
  intro a ha
  rw [Yz]
  congr 1
  exact propext funext_iff
lemma Uq {A B:Type} [Fintype A] [Nonempty A] [Fintype B] (f:A → B):
    ∑ b:B,f7 f b=1:=by
  unfold f7
  rw [← ZaM,ZbX]
  have hs (a:A):(∑ b:B,if f a=b then (1:ℝ) else 0)=1:=by simp
  simp only [hs,Zci,ZbY,nsmul_eq_mul,mul_one]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr ZdK)
lemma MK {A B V:Type} [Fintype A] [Fintype B]
    [AddCommMonoid V] [Module ℝ V] (f:A → B) (v:B → V):
    (Zaa A:ℝ)⁻¹ • (∑ a:A,v (f a))=∑ b:B,f7 f b • v b:=by
  unfold f7
  simp only [mul_smul,Finset.sum_smul,ite_smul,one_smul,zero_smul]
  rw [← ZcJ,ZbX]
  congr 1
  apply Zaj rfl
  intro a ha
  simp
end
section
lemma Xx {I:Type} [Fintype I] (q:I → ℕ):
    Zaa (sQ q)=∑ i:I,q i:=by
  simp only [sQ,Zef,Zan]
lemma trialSeedBitCount_le {I:Type} [Fintype I] (q:I → ℕ) (Q t:ℕ) (hq:∀ i,q i ≤ Q):
    Zaa (sQ (fun p:I×Fin t=>q p.1)) ≤ Zaa I*t*Q:=by
  rw [Xx,Zbx]
  simp only [Zci,ZbY,Zan,smul_eq_mul]
  calc
    (∑ i:I,t*q i) ≤ ∑ _i:I,t*Q:=ZbV (fun i hi=>ZbD t (hq i))
    _=Zaa I*t*Q:=by simp only [Zci,ZbY,smul_eq_mul];ring
end
section
open Matrix
open scoped Matrix ComplexConjugate ComplexOrder
lemma zk {I a b:Type} [Fintype I] [Fintype a] [Fintype b]
    (p:I → ℝ) (F:I → Op a →ₗ[ℂ] Op b) (X:Op a):
    dh p F X=∑ i,(p i:ℂ) • F i X:=by
  simp only [dh,ZfR,LinearMap.smul_apply]
lemma Us {I a b:Type} [Fintype I] [Fintype a] [Fintype b]
    (p:I → ℝ) (hp:∀ i,0 ≤ p i) (F:I → Op a →ₗ[ℂ] Op b)
    (hF:∀ i,Zex (F i)):
    Zex (dh p F):=by
  intro r X hX
  have he:ZdQ (dh p F) X=
      ∑ i,(p i:ℂ) • ZdQ (F i) X:=by
    ext j k
    simp only [ZdQ,zk,ZbJ,Zcf,ZdR]
  rw [he]
  apply Matrix.posSemidef_sum
  intro i hi
  have hh:=(hF i r X hX).smul (hp i)
  exact hh
lemma B2 {I a b:Type} [Fintype I] [Fintype a] [Fintype b]
    (p:I → ℝ) (hp:∀ i,0 ≤ p i) (hsum:∑ i,p i=1) (F:I → Op a →ₗ[ℂ] Op b)
    (hF:∀ i,Zbl (F i)):
    Zbl (dh p F):=by
  refine ⟨Us p hp F (fun i=>(hF i).1),?_⟩
  intro X
  rw [zk,Zfk]
  simp only [Zfa,smul_eq_mul,fun i=>(hF i).2 X]
  rw [← Zct]
  have acT:(∑ i,(p i:ℂ))=1:=by exact_mod_cast hsum
  rw [acT,one_mul]
end
section
open Matrix
open scoped Matrix ComplexConjugate ENNReal
lemma Uu {a b:Type} [Fintype a] [Fintype b] [Nonempty a] [Nonempty b]
    (S T:Op a →ₗ[ℂ] Op b) (hS:Zbl S)
    (hT:Zbl T) (p:ℝ) (hp:0≤p):
    diamond (fun X=>(p:ℂ) • (S X-T X))≤ZaX (2*p):=by
  apply (yk _ _).mpr
  intro Y hY
  have aei:stabilize (fun X=>(p:ℂ) • (S X-T X)) Y=
      (p:ℂ) • (cZ (r:=a) S Y-cZ (r:=a) T Y):=rfl
  have hs:Zau (cZ (r:=a) S Y)≤Zau Y:=
    traceNorm_positive_TP_contraction (cZ (r:=a) S)
      (xH S hS.1) (yi S hS.2) Y
  have ht:Zau (cZ (r:=a) T Y)≤Zau Y:=
    traceNorm_positive_TP_contraction (cZ (r:=a) T)
      (xH T hT.1) (yi T hT.2) Y
  apply ZcP
  rw [aei,KE,Zew,ZcD,abs_of_nonneg hp]
  have aaQ:Zau (cZ (r:=a) S Y-cZ (r:=a) T Y)≤
      Zau (cZ (r:=a) S Y)+Zau (cZ (r:=a) T Y):=by
    have hn:=KE (-1:ℂ) (cZ (r:=a) T Y)
    simp only [neg_one_smul,norm_neg,norm_one,one_mul] at hn
    simpa only [sub_eq_add_neg,hn] using L4
      (cZ (r:=a) S Y) (-(cZ (r:=a) T Y))
  exact (mul_le_mul_of_nonneg_left aaQ hp).trans (by nlinarith)
end
section
open Matrix
open scoped Matrix ComplexConjugate ENNReal
lemma Lz {I a b:Type} [Fintype I] [Nonempty I] [Fintype a] [Fintype b]
    (F:I → Op a →ₗ[ℂ] Op b) (hF:∀ i,Zbl (F i)):
    Zbl (br F):=by
  apply B2 _ (fun i=>inv_nonneg.mpr (ZbU _)) ?_ F hF
  simp only [Zci,ZbY,nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr ZdK)
lemma Jk {I a b:Type} [Fintype I] [Nonempty I]
    [Fintype a] [Fintype b] [Nonempty a] [Nonempty b]
    (F:I → Op a →ₗ[ℂ] Op b) (hF:∀ i,Zbl (F i))
    (p:I → ℝ) (hsum:∑ i,p i=1) (q:ℝ) (hq:0 ≤ q ∧ q ≤ 1)
    (hdom:∀ i,q*(Zaa I:ℝ)⁻¹ ≤ p i):
    diamond (fun X=>dh p F X-br F X) ≤ ZaX (2*(1-q)):=by
  let u:ℝ:=(Zaa I:ℝ)⁻¹
  have hu:∑ _i:I,u=1:=by
    simp only [u,Zci,ZbY,nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr ZdK)
  have hr:∀ i,0 ≤ p i-q*u:=fun i=>sub_nonneg.mpr (hdom i)
  have ab6:∑ i,(p i-q*u)=1-q:=by rw [Zfr,hsum,← ZaM,hu,mul_one]
  have hU:=Lz F hF
  by_cases he:q=1
  · have hp:p=fun _=>u:=by
      funext i
      have hh:p i-q*u ≤ ∑ j,(p j-q*u):=ZeW (fun j hj=>hr j) (Zat i)
      rw [ab6,he] at hh
      have hh':=hr i
      rw [he] at hh'
      linarith
    rw [hp]
    have hz:(fun X=>dh (fun _:I=>u) F X-br F X)=fun _=>0:=by funext X;exact sub_self _
    rw [hz,aae,he]
    simp
  · have acC:0 < 1-q:=by have hlt:=lt_of_le_of_ne hq.2 he;linarith
    let r:I → ℝ:=fun i=>(p i-q*u)/(1-q)
    have hr0:∀ i,0 ≤ r i:=fun i=>div_nonneg (hr i) acC.le
    have hrs:∑ i,r i=1:=by
      simp only [r,← Zeb,ab6]
      exact div_self (ne_of_gt acC)
    have hR:=B2 r hr0 hrs F hF
    have hcoeff (i:I):p i-u=(1-q)*(r i-u):=by dsimp only [r];field_simp [ne_of_gt acC];ring
    have ac9:dh p F-br F=
        ((1-q:ℝ):ℂ) • (dh r F-br F):=by
      unfold br dh
      simp only [smul_sub,ZcJ,← Zfr,← sub_smul,smul_smul]
      apply Zaj rfl
      intro i hi
      ext X j k
      simp only [LinearMap.sub_apply,LinearMap.smul_apply,Matrix.sub_apply,Zcf,smul_eq_mul]
      have hc:=congrArg (fun x:ℝ=>(x:ℂ)) (hcoeff i)
      simp only [Zfl,ZcZ,Zeg,mul_sub] at hc
      have hc':(p i:ℂ)-(u:ℂ)=((1-q:ℝ):ℂ)*(r i:ℂ)-((1-q:ℝ):ℂ)*(u:ℂ):=by
        simpa only [Zfl,Zeg] using hc
      change (p i:ℂ)*(F i X) j k-(u:ℂ)*(F i X) j k=
        (((1-q:ℝ):ℂ)*(r i:ℂ)-((1-q:ℝ):ℂ)*(u:ℂ))*(F i X) j k
      linear_combination (F i X) j k * hc'
    have abE:(fun X=>dh p F X-br F X)=
        fun X=>((1-q:ℝ):ℂ) • (dh r F X-br F X):=by
      funext X
      exact congrArg (fun L:Op a →ₗ[ℂ] Op b=>L X) ac9
    rw [abE]
    exact Uu _ _ hR hU (1-q) acC.le
end
section
open Matrix
lemma N_ {A I a b:Type} [Fintype A] [Fintype I] [Fintype a] [Fintype b]
    (e:A ≃ I) (F:I → Op a →ₗ[ℂ] Op b):
    br (fun x=>F (e x))=br F:=by
  unfold br dh
  rw [ZcF e]
  let u:ℝ:=(Zaa I:ℝ)⁻¹
  change (∑ x:A,(u:ℂ) • F (e x))=∑ i:I,(u:ℂ) • F i
  exact e.sum_comp (fun i=>(u:ℂ) • F i)
end
section
lemma M6 {m L:ℕ} (hm:0 < m) (t:ℕ) (a:Fin L) (x:Fin t → Fin L):
    gz hm (t+1) (ZbQ a x)=
      if h:a.val < m then ⟨a.val,h⟩ else gz hm t x:=by
  rfl
lemma Xn (m r:ℕ) (f:Fin m → ℝ) (z:ℝ):
    (∑ a:Fin (m+r),if h:a.val < m then f ⟨a.val,h⟩ else z)=∑ i:Fin m,f i+(r:ℝ)*z:=by
  induction r with
  | zero=>
    simp only [ZbG,Nat.cast_zero,zero_mul,add_zero]
    apply Zaj rfl
    intro a ha
    rw [dif_pos a.isLt]
  | succ r ih=>
    rw [show m+(r+1)=(m+r)+1 by omega,ZfN]
    have hs:(∑ a:Fin (m+r),if h:a.castSucc.val < m then f ⟨a.castSucc.val,h⟩ else z)=
        ∑ i:Fin m,f i+(r:ℝ)*z:=ih
    rw [hs,dif_neg (by change ¬m+r< m;omega)]
    push_cast
    ring
lemma Zf {m L:ℕ} (h:m ≤ L) (f:Fin m → ℝ) (z:ℝ):
    (∑ a:Fin L,if h:a.val < m then f ⟨a.val,h⟩ else z)=∑ i:Fin m,f i+((L-m:ℕ):ℝ)*z:=by
  obtain ⟨r,rfl⟩:=Nat.exists_eq_add_of_le h
  simpa only [Nat.add_sub_cancel_left] using Xn m r f z
lemma X2 {m L:ℕ} (hm:0 < m) (hLm:m ≤ L) (t:ℕ) (f:Fin m → ℝ):
    (∑ x:Fin (t+1) → Fin L,f (gz hm (t+1) x))=
      ((L^t:ℕ):ℝ)*(∑ i:Fin m,f i)+((L-m:ℕ):ℝ)*
        (∑ x:Fin t → Fin L,f (gz hm t x)):=by
  let e:=headTailEquiv (Fin L) t
  rw [← e.symm.sum_comp (fun x=>f (gz hm (t+1) x)),Zbx]
  have hs:∀ a:Fin L,
      (∑ x:Fin t → Fin L,f (gz hm (t+1) (e.symm (a,x))))=
        if h:a.val < m then ((L^t:ℕ):ℝ)*f ⟨a.val,h⟩ else
          ∑ x:Fin t → Fin L,f (gz hm t x):=by
    intro a
    change (∑ x:Fin t → Fin L,f (gz hm (t+1) (ZbQ a x)))=_
    by_cases ha:a.val < m
    · simp only [M6,dif_pos ha]
      simp only [Zci,ZbY,Zdp,Zan,nsmul_eq_mul]
    · simp only [M6,dif_neg ha]
  simp_rw [hs]
  rw [Zf hLm (fun i=>((L^t:ℕ):ℝ)*f i) (∑ x:Fin t → Fin L,f (gz hm t x))]
  rw [← ZaM]
end
section
lemma Rx {m L:ℕ} (hm:0< m) (f:Fin m → ℝ):
    km (L:=L) hm 0 f=f ⟨0,hm⟩:=by
  simp [km,gz]
lemma Ry {m L:ℕ} (hm:0< m) (hLm:m≤L) (t:ℕ) (f:Fin m → ℝ):
    km (L:=L) hm (t+1) f=
      (1-eK m L)*uR f+
        eK m L*km (L:=L) hm t f:=by
  have hL:(L:ℝ)≠0:=by exact_mod_cast ne_of_gt (hm.trans_le hLm)
  have hm':(m:ℝ)≠0:=by exact_mod_cast ne_of_gt hm
  have hsub:((L-m:ℕ):ℝ)=(L:ℝ)-(m:ℝ):=ZcO hLm
  unfold km eK uR
  rw [X2 hm hLm,ZdH,hsub,pow_succ]
  field_simp
  ring
lemma NL {m L:ℕ} (hm:0< m) (hLm:m≤L) (t:ℕ) (f:Fin m → ℝ):
    km (L:=L) hm t f=
      (1-(eK m L)^t)*uR f+
        (eK m L)^t*f ⟨0,hm⟩:=by
  induction t with
  | zero=>simp only [Rx,pow_zero,sub_self,zero_mul,one_mul,zero_add]
  | succ t ih=>rw [Ry hm hLm,ih,pow_succ];ring
lemma xd (m L:ℕ):0≤eK m L:=by
  unfold eK
  positivity
lemma yv {m L:ℕ} (hm:0< m) (hLm:m≤L) (yu:L≤2*m):
    eK m L≤(2:ℝ)⁻¹:=by
  have hL:0<(L:ℝ):=by exact_mod_cast hm.trans_le hLm
  unfold eK
  rw [div_le_iff₀ hL,ZcO hLm]
  have hs:(L:ℝ)≤2*(m:ℝ):=by exact_mod_cast yu
  norm_num
  linarith
lemma T7 {m L:ℕ} (hm:0< m) (hLm:m≤L) (yu:L≤2*m) (t:ℕ):
    (eK m L)^t≤((2:ℝ)^t)⁻¹:=by
  calc
    _≤((2:ℝ)⁻¹)^t:=pow_le_pow_left₀ (xd m L) (yv hm hLm yu) t
    _=((2:ℝ)^t)⁻¹:=inv_pow 2 t
end
section
lemma O6 {I:Type} (s:Finset I) (p:I → ℝ)
    (hp:∀ i∈s,0≤p i ∧ p i≤1):1-∏ i∈s,(1-p i)≤∑ i∈s,p i:=by
  classical
  induction s using Zfb with
  | empty=>simp
  | @insert i s hi ih=>
    have htail:∀ j∈s,0≤p j ∧ p j≤1:=fun j hj=>hp j (ZeB hj)
    have hI:=hp i (Finset.mem_insert_self i s)
    have hP:∏ j∈s,(1-p j)≤1:=Finset.prod_le_one (fun j hj=>sub_nonneg.mpr (htail j hj).2)
      (fun j hj=>by have hh:=(htail j hj).1;linarith)
    have hpos:0≤p i*(1-∏ j∈s,(1-p j)):=mul_nonneg hI.1 (sub_nonneg.mpr hP)
    rw [Finset.prod_insert hi,Zey hi]
    have hIH:=ih htail
    nlinarith
lemma U4 {I:Type} [Fintype I] (p:I → ℝ) (u:ℝ)
    (hp:∀ i,0≤p i ∧ p i≤1) (hu:∀ i,p i≤u):
    1-∏ i,(1-p i)≤(Zaa I:ℝ)*u:=by
  calc
    _≤∑ i,p i:=O6 ZbI p (fun i _=>hp i)
    _≤∑ _i:I,u:=ZbV (fun i _=>hu i)
    _=_:=by simp only [Zci,ZbY,nsmul_eq_mul]
lemma V2 (N accuracy:ℕ):
    2*(N:ℝ)*((2:ℝ)^(gW N accuracy))⁻¹≤((2:ℝ)^accuracy)⁻¹:=by
  have hN:(N:ℝ)≤(2:ℝ)^(ZcS 2 (N+1)):=by
    have hh:=ZeM (by decide:1<2) (N+1)
    have hn:N≤2^(ZcS 2 (N+1)):=by omega
    exact_mod_cast hn
  have adr:(N:ℝ)*((2:ℝ)^(ZcS 2 (N+1)))⁻¹≤1:=
    (mul_inv_le_iff₀ (by positivity)).mpr (by simpa only [one_mul] using hN)
  have he:2*(N:ℝ)*((2:ℝ)^(gW N accuracy))⁻¹=
      ((2:ℝ)^accuracy)⁻¹*((N:ℝ)*((2:ℝ)^(ZcS 2 (N+1)))⁻¹):=by
    unfold gW
    rw [pow_succ,pow_add]
    simp only [mul_inv_rev]
    norm_num
    ring
  rw [he]
  exact (mul_le_mul_of_nonneg_left adr (by positivity)).trans_eq (mul_one _)
end
section
lemma Pl {m L:ℕ} (hm:0 < m) (hLm:m ≤ L) (t:ℕ) (i:Fin m):
    f7 (gz (L:=L) hm t) i=
      (1-(eK m L)^t)*(m:ℝ)⁻¹+(eK m L)^t*(if i=⟨0,hm⟩ then 1 else 0):=by
  have hh:=NL (L:=L) hm hLm t (fun j=>if j=i then (1:ℝ) else 0)
  simpa only [km,f7,Zdp,Zan,ZdH,
    uR,Zcg,ZdD,Zat,if_true,mul_one,eq_comm] using hh
lemma OX {I:Type} [Fintype I] {m L:I → ℕ}
    (hm:∀ i,0 < m i) (hLm:∀ i,m i ≤ L i) (yu:∀ i,L i ≤ 2*m i) (t:ℕ):
    0 ≤ kl m L t ∧ kl m L t ≤ 1:=by
  have hp (i:I):0 ≤ (eK (m i) (L i))^t ∧ (eK (m i) (L i))^t ≤ 1:=by
    refine ⟨pow_nonneg (xd _ _) _,?_⟩
    apply pow_le_one₀ (xd _ _)
    exact (yv (hm i) (hLm i) (yu i)).trans (by norm_num)
  exact ⟨Finset.prod_nonneg (fun i hi=>sub_nonneg.mpr (hp i).2),
    Finset.prod_le_one (fun i hi=>sub_nonneg.mpr (hp i).2) (fun i hi=>by have hh:=(hp i).1;linarith)⟩
lemma K9 {I:Type} [Fintype I] {m L:I → ℕ}
    (hm:∀ i,0 < m i) (hLm:∀ i,m i ≤ L i) (yu:∀ i,L i ≤ 2*m i) (t:ℕ):
    1-kl m L t ≤ (Zaa I:ℝ)*((2:ℝ)^t)⁻¹:=by
  apply U4
  · intro i
    refine ⟨pow_nonneg (xd _ _) _,?_⟩
    apply pow_le_one₀ (xd _ _)
    exact (yv (hm i) (hLm i) (yu i)).trans (by norm_num)
  · intro i
    exact T7 (hm i) (hLm i) (yu i) t
lemma Qd {I:Type} [Fintype I] {m L:I → ℕ}
    (hm:∀ i,0 < m i) (hLm:∀ i,m i ≤ L i) (yu:∀ i,L i ≤ 2*m i)
    (t:ℕ) (y:∀ i,Fin (m i)):
    kl m L t*(Zaa (∀ i,Fin (m i)):ℝ)⁻¹ ≤
      f7 (jF (L:=L) hm t) y:=by
  unfold jF
  rw [W6]
  have hbase:kl m L t*(Zaa (∀ i,Fin (m i)):ℝ)⁻¹=
      ∏ i:I,((1-(eK (m i) (L i))^t)*(m i:ℝ)⁻¹):=by
    simp only [kl,Fintype.card_pi,Zan,Nat.cast_prod,
      Finset.prod_mul_distrib,Finset.prod_inv_distrib]
  rw [hbase]
  apply ZfW
  · intro i hi
    have hp:(eK (m i) (L i))^t ≤ 1:=by
      apply pow_le_one₀ (xd _ _)
      exact (yv (hm i) (hLm i) (yu i)).trans (by norm_num)
    exact mul_nonneg (sub_nonneg.mpr hp) (inv_nonneg.mpr (ZbU _))
  · intro i hi
    rw [Pl (hm i) (hLm i)]
    have hh:0 ≤ (eK (m i) (L i))^t*(if y i=⟨0,hm i⟩ then (1:ℝ) else 0):=mul_nonneg (pow_nonneg (xd _ _) _) (by split_ifs <;> norm_num)
    linarith
end
section
open Matrix
lemma Ts {A I a b:Type} [Fintype A] [Fintype I] [Fintype a] [Fintype b]
    (f:A → I) (F:I → Op a →ₗ[ℂ] Op b):
    dh (fun _:A=>(Zaa A:ℝ)⁻¹) (fun x=>F (f x))=
      dh (f7 f) F:=by
  have hh:=MK f F
  unfold dh
  rw [← ZcJ]
  exact hh
end
section
open Matrix
open scoped ENNReal
lemma R4 {I a b:Type} [Fintype I] [Fintype a] [Fintype b] [Nonempty a] [Nonempty b]
    {m L:I → ℕ} (hm:∀ i,0 < m i) (hLm:∀ i,m i ≤ L i) (yu:∀ i,L i ≤ 2*m i)
    (t:ℕ) (F:(∀ i,Fin (m i)) → Op a →ₗ[ℂ] Op b)
    (hF:∀ y,Zbl (F y)):
    diamond (fun X=>br (fun x:∀ i,Fin t → Fin (L i)=>F (jF hm t x)) X-
      br F X) ≤ ZaX (2*(Zaa I:ℝ)*((2:ℝ)^t)⁻¹):=by
  letI:∀ i,NeZero (m i):=fun i=>⟨ZcG (hm i)⟩
  letI:∀ i,NeZero (L i):=fun i=>⟨ZcG ((hm i).trans_le (hLm i))⟩
  have ac9:br (fun x:∀ i,Fin t → Fin (L i)=>F (jF hm t x))=
      dh (f7 (jF (L:=L) hm t)) F:=Ts _ _
  rw [ac9]
  have hdom:=Jk F hF (f7 (jF (L:=L) hm t))
    (Uq _) (kl m L t) (OX hm hLm yu t)
    (Qd hm hLm yu t)
  apply hdom.trans
  apply ZcP
  have hh:=mul_le_mul_of_nonneg_left (K9 hm hLm yu t) (by norm_num:(0:ℝ) ≤ 2)
  simpa only [mul_assoc] using hh
lemma GZ {I a b:Type} [Fintype I] [Fintype a] [Fintype b] [Nonempty a] [Nonempty b]
    {m L:I → ℕ} (hm:∀ i,0 < m i) (hLm:∀ i,m i ≤ L i) (yu:∀ i,L i ≤ 2*m i)
    (r:ℕ) (F:(∀ i,Fin (m i)) → Op a →ₗ[ℂ] Op b)
    (hF:∀ y,Zbl (F y)):
    diamond (fun X=>br (fun x:∀ i,Fin (gW (Zaa I) r) → Fin (L i)=>
      F (jF hm (gW (Zaa I) r) x)) X-br F X) ≤
      ZaX (((2:ℝ)^r)⁻¹):=by
  apply (R4 hm hLm yu _ F hF).trans
  exact ZcP (V2 (Zaa I) r)
end
section
lemma Ak (m:ℕ):m<2^ch m:=by
  have h:=ZeM (by decide:1<2) (m+1)
  unfold ch
  omega
lemma rejectionWidth_half {m:ℕ} (hm:0< m):2^ch m≤2*m:=by
  have hq:=qU hm
  have h:=Nat.pow_pred_clog_lt_self (by decide:1<2) (show 1< m+1 by omega)
  change 2^(ch m-1)< m+1 at h
  have he:ch m=(ch m-1)+1:=by omega
  rw [he,pow_succ]
  nlinarith
end
section
open Matrix
open scoped ENNReal
lemma diamond_rejection_bit_samples {I a b:Type} [Fintype I] [Fintype a] [Fintype b] [Nonempty a] [Nonempty b]
    {m:I → ℕ} (hm:∀ i,0 < m i) (r:ℕ)
    (F:(∀ i,Fin (m i)) → Op a →ₗ[ℂ] Op b) (hF:∀ y,Zbl (F y)):
    diamond (fun X=>br (fun seed:Bits (ng m (gW (Zaa I) r))=>
      F (n9 hm (gW (Zaa I) r) seed)) X-br F X) ≤
      ZaX (((2:ℝ)^r)⁻¹):=by
  have he:=N_
    (trialSeedBitsEquiv (fun i=>ch (m i)) (gW (Zaa I) r))
    (fun x=>F (jF hm (gW (Zaa I) r) x))
  change br (fun seed=>F (n9 hm (gW (Zaa I) r) seed))=_ at he
  rw [he]
  exact GZ hm (fun i=>(Ak (m i)).le)
    (fun i=>rejectionWidth_half (hm i)) r F hF
lemma SR {I:Type} [Fintype I] (m:I → ℕ) (Q t:ℕ)
    (hQ:∀ i,ch (m i) ≤ Q):ng m t ≤ Zaa I*t*Q:=
  trialSeedBitCount_le _ Q t hQ
end
section
namespace HookContent
attribute [local instance] RandomDimReduction.Channel.HookContent.staticSlotsGridDecEq
lemma VU {nu:YoungDiagram} {b B:ℕ} (hB:nu.cells.card ≤ B)
    (hb:nu.colLen 0 ≤ b) (f:ContentTabloid nu b → ℂ):
    (Zaa (lG B b):ℂ)⁻¹ * (∑ x:lG B b,f (ot hB hb x))=
      (Zaa (ContentTabloid nu b):ℂ)⁻¹ * (∑ C:ContentTabloid nu b,f C):=by
  letI:Nonempty (lG B b):=⟨fun c=> ⟨0,contentSlotWidth_pos b c⟩⟩
  exact yf (staticContentEquiv hB hb) f
lemma VT {nu:YoungDiagram} {b B:ℕ} (hB:nu.cells.card ≤ B)
    (hb:1 ≤ b) (wY:nu.colLen 0 ≤ b) (hn:0 < nu.cells.card) (f:BoundedSemistandard nu b → ℂ):
    (Zaa (lG B b):ℂ)⁻¹ *
      (∑ x:lG B b,f (forward hB (ot hB wY x)).1)=
      (Zaa (BoundedSemistandard nu b):ℂ)⁻¹ * (∑ T:BoundedSemistandard nu b,f T):=by
  rw [VU hB wY (fun C=> f (forward hB C).1)]
  exact hookContent_uniform hB hb wY hn f
end HookContent
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise ENNReal
lemma X4 (d:ℕ) (hd:1 ≤ d):
    (qubits d:ℝ) ≤ Zbm d / Zbm 2 + 1:=by
  have hlog:0 ≤ Real.logb (2:ℝ) d:=Real.logb_nonneg (by norm_num) (by exact_mod_cast hd)
  have h:=(Nat.ceil_lt_add_one hlog).le
  change (⌈Real.logb (2:ℕ) (d:ℝ)⌉₊:ℝ) ≤ _ at h
  rw [Real.natCeil_logb_natCast 2 d] at h
  exact h
end
section
lemma CO {n d:ℕ} (hn:0 < n) (hd:1 ≤ d):
    0 < bF n d:=
  Nat.clog_pos (by decide) (by omega)
lemma BW (n d:ℕ):d+n < 2^bF n d:=by
  exact Nat.lt_of_lt_of_le (Zda (d+n)) (ZeM (by decide) (d+n+1))
lemma NY {n k d:ℕ} (hkd:k ≤ d):
    bF n k ≤ bF n d:=
  Zge 2 (by omega)
lemma zt (n d:ℕ):qubits d ≤ bF n d:=
  Zge 2 (by omega)
lemma Qn (n d:ℕ) (hd:1 ≤ d):
    bF n d ≤ qubits d+n+1:=by
  apply (Nat.clog_le_iff_le_pow (by decide:1 < 2)).mpr
  have hn:n+1 ≤ 2^n:=Zdk
  have hn':n+2 ≤ 2^(n+1):=by rw [pow_succ];have hp:=Nat.two_pow_pos n;omega
  calc
    d+n+1 ≤ d*(n+2):=by nlinarith
    _ ≤ 2^qubits d*2^(n+1):=Zdf (ZeM (by decide) d) hn'
    _=2^(qubits d+n+1):=by rw [← pow_add];congr 1
lemma FH (n d:ℕ) (hd:1 ≤ d):
    (bF n d:ℝ) ≤ (n:ℝ)+Zbm d/Zbm 2+2:=by
  have h:=Qn n d hd
  have hr:(bF n d:ℝ) ≤ (qubits d:ℝ)+(n:ℝ)+1:=by exact_mod_cast h
  have hq:=X4 d hd
  linarith
end
section
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma V1 {q m:ℕ} (hm:0 < m) (hfit:m < 2^q):
    ∀ (t:ℕ) (x:Fin t → Fin q → Bool),
      af (qD q m t x)=
        (gz (L:=2^q) hm t (fun i=>v8 q (x i))).val:=by
  intro t
  induction t with
  | zero=>
    intro x
    exact bL (by positivity:0<2^q)
  | succ t ih=>
    intro x
    have hp:kS (x 0) (au q m)=true ↔ af (x 0) < m:=by
      rw [xb,bL hfit]
    unfold qD gz
    change af (if kS (x 0) (au q m) then x 0 else
      qD q m t (fun i=>x i.succ))=
      (if h:af (x 0) < m then (⟨af (x 0),h⟩:Fin m) else
        gz hm t (fun i=>v8 q (x i.succ))).val
    by_cases h:af (x 0) < m
    · rw [if_pos (hp.mpr h),dif_pos h]
    · rw [if_neg (fun hh=>h (hp.mp hh)),dif_neg h]
      exact ih _
end
section
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma rejectionBitWords_value {I:Type} [Fintype I] {m:I → ℕ} (hm:∀ i,0 < m i)
    (t Q:ℕ) (hQ:∀ i,ch (m i) ≤ Q) (x:Bits (ng m t)) (i:I):
    af (fun k=> px m t Q x (i,k))=(n9 hm t x i).val:=by
  change af (nk Q (qD (ch (m i)) (m i) t
    (fun j k=> x (vE m t i j k))))=_
  rw [yd]
  · exact V1 (hm i) (Ak (m i)) t _
  · exact (cX _).trans_le (Zbo (by decide) (hQ i))
end
section
lemma NZ {n k:ℕ} (hk:1 ≤ k) (i:aE n):
    b5 n k i ≤ k+n:=by
  cases i with
  | inl c=>
    have hc:=c.2.isLt
    change max 1 (k+c.2.val-c.1.val) ≤ k+n
    omega
  | inr j=> change k ≤ k+n;omega
lemma implementationChoice_rejectionWidth {n k:ℕ} (hk:1 ≤ k) (i:aE n):
    ch (b5 n k i) ≤ bF n k:=by
  apply Zge 2
  have h:=NZ hk i
  omega
lemma implementationChoice_card (n:ℕ):Zaa (aE n)=n*n+n:=by
  simp only [aE,HookGrid,Zck,ZaL,Zan]
lemma GV {n k:ℕ} (hk:1 ≤ k) (f:Word n k → ℂ):
    (Zaa (a4 n k):ℂ)⁻¹*
      (∑ x:a4 n k,f (jd n k x).2)=
      (Zaa (Word n k):ℂ)⁻¹*(∑ w:Word n k,f w):=by
  letI:Nonempty (a4 n k):=
    ⟨fun i=> ⟨0,h8 hk i⟩⟩
  exact yf ((jd n k).trans (Equiv.prodComm _ _)) f
end
section
open Matrix
lemma Dc {I J K:Type} [Fintype I] [Fintype J] [Fintype K]
    (control:I → Bool) (rest:K → Bool) (x y:Bits (Zaa J)):
    (fun z:aS (eQ I J K)=> jk control rest x z.val)=
      (fun z:aS (eQ I J K)=> jk control rest y z.val):=by
  funext z
  obtain ⟨w,hw⟩:=(Zaf (dR I J K)).surjective z.val
  rw [← hw]
  simp only [jk,aI,ZaQ,Zah]
  rcases w with i|(j|k)
  · rfl
  · exact (z.property (Zaf J j) (by
      simp only [eQ,Zas,Zah]
      exact hw)).elim
  · rfl
lemma PI {I J K:Type} [Fintype I] [Fintype J] [Fintype K]
    (control:I → Bool) (rest:K → Bool):
    ia (J:=J) control rest=
      aJ (eQ I J K)
        (fun j:aS (eQ I J K)=> jk control rest (fun _=> false) j.val):=by
  apply ZbT
  intro y
  apply (aU (eQ I J K)).injective
  rw [aR]
  exact ZaA (tS control rest y)
    (Dc control rest y (fun _=> false))
lemma blockTargetEmbedding_intertwines {I J K:Type} [Fintype I] [Fintype J] [Fintype K]
    (control:I → Bool) (rest:K → Bool) (U:Op (Bits (Zaa J))):
    aP (eQ I J K) U*aa (ia control rest)=
      aa (ia control rest)*U:=by
  rw [PI]
  exact liftWireMatrix_attach_intertwines _ _ _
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
end
section
open Matrix
open scoped Matrix ComplexConjugate
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
end
section
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
end
section
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
end
section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
end
section
set_option maxHeartbeats 400000
open Matrix
open scoped Matrix ComplexConjugate
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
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
end
section
open Matrix
open scoped Matrix ComplexConjugate
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
end
section
open Matrix
open scoped Matrix ComplexConjugate
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
end
section
open Matrix
open scoped Matrix ComplexConjugate
end
section
open Matrix
open scoped Matrix ComplexConjugate
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
lemma B7 {ι:Type} {F n m:ι → ℕ}
    (hF:∀ x,1 ≤ F x) (hn:NaturalPolynomialBound F n) (hm:NaturalPolynomialBound F m):
    NaturalPolynomialBound F (fun x=> iU (n x) (m x)):=by
  have hlog:=hm.xE
  unfold iU qubits
  with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
end
section
set_option maxHeartbeats 400000
open Matrix
open scoped Matrix ComplexConjugate
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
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
end
section
open Matrix
open scoped Matrix ComplexConjugate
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
end
section
open Matrix
open scoped Matrix ComplexConjugate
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
end
section
open Matrix
open scoped Matrix ComplexConjugate
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
end
section
open Matrix
open scoped Matrix ComplexConjugate
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
end
section
set_option maxHeartbeats 800000
open Matrix
open scoped Matrix ComplexConjugate
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
end
section
open Matrix
open scoped Matrix ComplexConjugate
end
section
open Matrix
open scoped Matrix ComplexConjugate
variable {a b t:Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b] [DecidableEq t]
end
section
open Matrix
open scoped Matrix ComplexConjugate
end
section
set_option maxHeartbeats 600000
open Matrix
open scoped Matrix ComplexConjugate
open QAlgorithms.Papers.Independent.Renew46.P26
end
section
set_option maxHeartbeats 600000
open Matrix
open scoped Matrix ComplexConjugate
end
section
set_option maxHeartbeats 800000
open Matrix
open scoped Matrix ComplexConjugate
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
lemma wT (hF:∀ x,1 ≤ F x)
    (hn:NaturalPolynomialBound F n) (hq:NaturalPolynomialBound F q):
    NaturalPolynomialBound F (fun x=> cw (n x) (q x)):=by
  have hB:NaturalPolynomialBound F (fun x=> n x+1):=by with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
  have hW:=ym hF hB hq
  unfold cw
  with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
lemma Ay (hF:∀ x,1 ≤ F x)
    (hn:NaturalPolynomialBound F n) (hq:NaturalPolynomialBound F q) (hr:NaturalPolynomialBound F r):
    NaturalPolynomialBound F (fun x=> pl (n x) (q x) (r x)):=by
  have hB:NaturalPolynomialBound F (fun x=> n x+1):=by with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
  have hW:=wT hF hn hq
  have hS:=Ad hF hB hq hr
  unfold pl
  with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
lemma Cg (hF:∀ x,1 ≤ F x)
    (hn:NaturalPolynomialBound F n) (hm:NaturalPolynomialBound F m) (hL:NaturalPolynomialBound F L):
    NaturalPolynomialBound F (fun x=> gl (n x) (m x) (L x)):=by
  have hq:NaturalPolynomialBound F (fun x=> qubits (m x)):=hm.xE
  have hB:NaturalPolynomialBound F (fun x=> n x+1):=by with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
  have hW:=wT hF hn hq
  have hG:=B7 hF hB hm
  unfold gl
  with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
lemma Ap (hF:∀ x,1 ≤ F x)
    (hn:NaturalPolynomialBound F n) (hm:NaturalPolynomialBound F m)
    (hL:NaturalPolynomialBound F L) (hr:NaturalPolynomialBound F r):
    NaturalPolynomialBound F (fun x=> gA (n x) (m x) (L x) (r x)):=by
  have hq:NaturalPolynomialBound F (fun x=> qubits (m x)):=hm.xE
  have hUpW:=wT hF hn hq
  have hW:NaturalPolynomialBound F (fun x=> aq (n x) (m x)):=by
    unfold aq
    with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
  have hp:NaturalPolynomialBound F (fun x=> r x+aq (n x) (m x)):=by with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
  have hUp:=Ay hF hn hq hp
  have hYoung:=Cg hF hn hm hL
  unfold gA
  with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
end
section
variable {ι:Type} {F n B q m:ι → ℕ}
lemma Cv (hF:∀ x,1 ≤ F x)
    (hn:NaturalPolynomialBound F n) (hB:NaturalPolynomialBound F B) (hq:NaturalPolynomialBound F q):
    NaturalPolynomialBound F (fun x=> mC (n x) (B x) (q x)):=by
  unfold mC
  with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
lemma GN (hF:∀ x,1 ≤ F x) (hn:NaturalPolynomialBound F n):
    NaturalPolynomialBound F (fun x=> pz (n x)):=by
  have hB:NaturalPolynomialBound F (fun x=> n x+1):=by with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
  have hBB:=hB.mul hB
  have hlog:=hBB.xE
  unfold pz ay qubits
  with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
lemma BE (hF:∀ x,1 ≤ F x)
    (hn:NaturalPolynomialBound F n) (hm:NaturalPolynomialBound F m):
    NaturalPolynomialBound F (fun x=> qF (n x) (m x)):=by
  have hB:NaturalPolynomialBound F (fun x=> n x+1):=by with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
  have hq:NaturalPolynomialBound F (fun x=> qubits (m x)):=hm.xE
  have hgrid:=Cv hF hn hB hq
  unfold qF nA
  with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
lemma BD (hF:∀ x,1 ≤ F x)
    (hn:NaturalPolynomialBound F n) (hm:NaturalPolynomialBound F m):
    NaturalPolynomialBound F (fun x=> lN (n x) (m x)):=by
  have hq:NaturalPolynomialBound F (fun x=> qubits (m x)):=hm.xE
  have hUpW:=wT hF hn hq
  have hW:NaturalPolynomialBound F (fun x=> aq (n x) (m x)):=by
    unfold aq
    with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
  have hTag:=GN hF hn
  have hRest:=BE hF hn hm
  unfold lN
  with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
end
section
set_option maxHeartbeats 600000
open Matrix
open scoped Matrix ComplexConjugate
end
section
open Matrix
open scoped Matrix ComplexConjugate ENNReal
lemma BF {ι:Type} {F n m r:ι → ℕ}
    (hF:∀ x,1 ≤ F x) (hn:NaturalPolynomialBound F n) (hm:NaturalPolynomialBound F m)
    (hr:NaturalPolynomialBound F r):
    NaturalPolynomialBound F (fun x=> iz (n x) (m x) (r x)):=by
  have hL:NaturalPolynomialBound F (fun x=> 2*n x):=by with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
  have hConj:=Ap hF hn hm hL hr
  have hSwap:=BD hF hn hm
  have hq:NaturalPolynomialBound F (fun x=> qubits (m x)):=hm.xE
  have hUp:=wT hF hn hq
  unfold iz aq
  with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
end
section
lemma Tp (N q:ℕ):
    rY N q=N*(q+q)+(N*2+
      ((∑ t:Fin N,(t.val+1)*(t.val+1))+
        ((∑ t:Fin N,(t.val+1)*(t.val+1))+
          ∑ t:Fin N,ay (t.val+1)))):=by
  simp only [rY,g_,vW,FourierCandidateIndex,
    Zck,ZaL,Zan,Zef]
lemma Lw (N:ℕ):
    (∑ t:Fin N,(t.val+1)*(t.val+1)) ≤ N*(N*N):=by
  have h:=Finset.sum_le_card_nsmul ZbI
    (fun t:Fin N=> (t.val+1)*(t.val+1)) (N*N) (by
      intro t _
      exact Zgg (by omega))
  simpa only [Zdq,smul_eq_mul] using h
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
open scoped ComplexConjugate
open BooleanPrograms
end
section
end
section
end
section
open Matrix
end
section
end
section
open Matrix
end
section
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
end
section
open Matrix
open scoped Matrix ComplexConjugate
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
end
section
open QAlgorithms.Papers.Independent.Renew46.P26
end
section
lemma UM (n r q:ℕ):aD n r q=2*(n*r)+3*(n*q)+rY n q:=by
  simp only [aD,o9,Zck,Zan,rY]
  omega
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
end
section
lemma Hl (B:ℕ):ay B ≤ B*B+1:=by
  have h:ZcS 2 (B*B) ≤ B*B:=
    ZfY (Nat.lt_two_pow_self.le:B*B ≤ 2^(B*B))
  exact Zek h 1
lemma Qx (N:ℕ):
    (∑ t:Fin N,ay (t.val+1)) ≤ N*(N*N+1):=by
  have h:=Finset.sum_le_card_nsmul ZbI
    (fun t:Fin N=> ay (t.val+1)) (N*N+1) (by
      intro t _
      exact (Hl _).trans
        (Zek (Zgg (by omega)) 1))
  simpa only [Zdq,smul_eq_mul] using h
lemma fourierArenaWidth_bound (N q:ℕ):
    ao N q ≤ N*q+N*(q+q)+(N*2+(N*(N*N)+(N*(N*N)+N*(N*N+1)))):=by
  unfold ao
  rw [Tp]
  have hg:=Lw N
  have hc:=Qx N
  omega
lemma wR {ι:Type} {F N q:ι → ℕ}
    (hF:∀ x,1 ≤ F x) (hN:NaturalPolynomialBound F N) (hq:NaturalPolynomialBound F q):
    NaturalPolynomialBound F (fun x=> ao (N x) (q x)):=by
  have hb:NaturalPolynomialBound F (fun x=> N x*q x+N x*(q x+q x)+
      (N x*2+(N x*(N x*N x)+(N x*(N x*N x)+N x*(N x*N x+1))))):=by with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
  exact hb.mono (fun x=> fourierArenaWidth_bound (N x) (q x))
end
section
open Matrix
open scoped Matrix ComplexConjugate
lemma zZ {ι:Type} {F n m r:ι → ℕ}
    (hF:∀ x,1 ≤ F x) (hn:NaturalPolynomialBound F n) (hm:NaturalPolynomialBound F m)
    (hr:NaturalPolynomialBound F r):
    NaturalPolynomialBound F (fun x=> jM (n x) (m x) (r x)):=by
  have hq:NaturalPolynomialBound F (fun x=> qubits (m x)):=hm.xE
  have hUp:=wT hF hn hq
  have hW:NaturalPolynomialBound F (fun x=> aq (n x) (m x)):=by
    unfold aq
    with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
  have acW:NaturalPolynomialBound F (fun x=> r x+
      (aq (n x) (m x)+2)*(3*(n x+1))):=by with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
  have hS:=BF hF hn hm acW
  unfold jM
  with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
end
section
lemma NaturalPolynomialBound.aaV {ι:Type} {A:ι → Type} [∀ x,Fintype (A x)]
    {B:ι → ℕ} {f:∀ x,A x → ℕ}
    (h:NaturalPolynomialBound (fun p:Σ x,A x=> B p.1) (fun p=> f p.1 p.2)):
    NaturalPolynomialBound B (fun x=> Finset.univ.sup (f x)):=by
  obtain ⟨c,K,h⟩:=h
  refine ⟨c,K,?_⟩
  intro x
  apply Finset.sup_le
  intro i _
  exact h ⟨x,i⟩
lemma NaturalPolynomialBound.precomp {ι κ:Type} {B f:ι → ℕ}
    (h:NaturalPolynomialBound B f) (g:κ → ι):
    NaturalPolynomialBound (B ∘ g) (f ∘ g):=by
  obtain ⟨c,K,h⟩:=h
  exact ⟨c,K,fun x=> h (g x)⟩
end
section
set_option maxHeartbeats 800000
open Matrix
open scoped Matrix ComplexConjugate
lemma Bw {ι:Type} {F N m r:ι → ℕ}
    (hF:∀ x,1 ≤ F x) (hN:NaturalPolynomialBound F N) (hm:NaturalPolynomialBound F m)
    (hr:NaturalPolynomialBound F r):
    NaturalPolynomialBound F (fun x=> tl (N x) (m x) (r x)):=by
  have hn':NaturalPolynomialBound (fun p:Σ x,Fin (N x)=> F p.1) (fun p=> p.2.val):=
    (hN.precomp ZcI).mono (fun p=> ZaJ p.2.isLt)
  have hF':∀ p:Σ x,Fin (N x),1 ≤ F p.1:=fun p=> hF p.1
  have hs:=zZ hF' hn' (hm.precomp ZcI) (hr.precomp ZcI)
  have hmax:=NaturalPolynomialBound.aaV (A:=fun x=> Fin (N x)) (B:=F)
    (f:=fun x t=> jM t.val (m x) (r x)) hs
  have hw:=wR hF hN hm.xE
  exact hw.add hF hmax
lemma yx {ι:Type} {F N q:ι → ℕ}
    (hF:∀ x,1 ≤ F x) (hN:NaturalPolynomialBound F N) (hq:NaturalPolynomialBound F q):
    NaturalPolynomialBound F (fun x=> np (N x) (q x)):=by
  have hw:=wR hF hN hq
  unfold np
  with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
end
section
lemma Er:
    NaturalPolynomialBound (fun x:ℕ×ℕ×ℕ=> x.1+x.2.1+x.2.2+2)
      (fun x=> p0 x.1 x.2.1 x.2.2):=by
  let F:ℕ×ℕ×ℕ → ℕ:=fun x=> x.1+x.2.1+x.2.2+2
  have hF:∀ x,1 ≤ F x:=by intro x;dsimp [F];omega
  have hN:NaturalPolynomialBound F (fun x=> x.1):=
    (NaturalPolynomialBound.base F).mono (by intro x;dsimp [F];omega)
  have hr:NaturalPolynomialBound F (fun x=> x.2.1):=
    (NaturalPolynomialBound.base F).mono (by intro x;dsimp [F];omega)
  have hp:NaturalPolynomialBound F (fun x=> x.2.2):=
    (NaturalPolynomialBound.base F).mono (by intro x;dsimp [F];omega)
  have ha:NaturalPolynomialBound F (fun x=> x.1*x.2.1):=hN.mul hr
  have hb:NaturalPolynomialBound F (fun x=> qubits x.1):=hN.xE
  have hA:NaturalPolynomialBound F (fun x=> ch x.1):=by unfold ch;with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
  have hs:NaturalPolynomialBound F (fun x=> oQ x.1 x.2.1):=by
    unfold oQ
    with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
  have hW:NaturalPolynomialBound F (fun x=> dX x.1 x.2.1):=by
    unfold dX
    with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
  have aaU:NaturalPolynomialBound F (fun x=> x.2.2+(dX x.1 x.2.1+2)*(x.1-1)):=by
    with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
  have hc:=w9 hF ha hb hA hs hs aaU
  unfold p0
  with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
end
section
open Matrix
end
section
open Matrix
end
section
end
section
open BooleanPrograms
end
section
end
section
open BooleanPrograms
end
section
set_option maxHeartbeats 600000
open BooleanPrograms
end
section
open Matrix
open scoped Matrix ComplexConjugate
end
section
end
section
open Matrix
open BooleanPrograms
end
section
open Matrix
open scoped Matrix ComplexConjugate
lemma Xh (b:Bool):
    (nM:Op Bool) b false=(Zac 2 / 2:ℝ):=by
  cases b <;> simp [nM,realRotationUnitary_apply,Real.cos_pi_div_four,Real.sin_pi_div_four]
end
section
open Matrix
open scoped Matrix ComplexConjugate
lemma Yq (q:ℕ) (x:Bits q):
    aJ (lz q) (fun _=>false) x=Zcy x false:=by
  funext i
  refine Fin.lastCases ?_ (fun j=>?_) i
  · rw [Zeo]
    exact zD (lz q) (fun _=>false) x
      ⟨Zal q,fun j=>ZfX j⟩
  · rw [Zep]
    exact xS (lz q) (fun _=>false) x j
lemma update_snoc_last {q:ℕ} (x:Bits q) (b v:Bool):
    Zag (Zcy x b:Bits (q+1)) (Zal q) v=Zcy x v:=by
  funext i
  refine Fin.lastCases ?_ (fun j=>?_) i
  · simp only [ZaK,Zeo]
  · simp only [Zax (ZfX j),Zep]
lemma Cu (q:ℕ):
    rb q=∑ x:Bits q,((Zac 2/2:ℝ)^q:ℂ) • ak x:=by
  funext y
  simp only [Zcn,Zco,smul_eq_mul,ak,mul_ite,mul_one,mul_zero]
  rw [ZdD,if_pos (Zat y)]
  rfl
lemma QT (q:ℕ):
    (gp q:Op (Bits q))*ᵥbasisColumn (fun _=>false)=rb q:=by
  induction q with
  | zero=>
    rw [gp,Zdl,ZbW]
    funext x
    have hx:x=(fun _:Fin 0=>false):=by funext i;exact i.elim0
    simp only [ak,hx,if_pos rfl,if_true,rb,pow_zero,Zeg]
  | succ q ih=>
    have hzero:Zcy (fun _:Fin q=>false) false=(fun _:Fin (q+1)=>false):=by
      funext i;refine Fin.lastCases ?_ (fun j=>?_) i <;> simp
    have hl:=w6 (lz q) (fun _=>false)
      (gp q:Op (Bits q)) (fun _=>false)
      (fun _:Bits q=>((Zac 2/2:ℝ)^q:ℂ)) (fun x=>x)
      (ih.trans (Cu q))
    simp_rw [Yq] at hl
    rw [hzero] at hl
    rw [gp,ZbA]
    change (gateMatrix (.one (Zal q) nM)*
      aP (lz q) (gp q:Op (Bits q)))*ᵥbasisColumn (fun _=>false)=_
    rw [← Zap,hl,Zbs]
    simp_rw [Zba,Wp,Zeo,Xh,
      ZcJ,smul_smul,update_snoc_last]
    have hp:((Zac 2/2:ℝ)^q:ℂ)*(Zac 2/2:ℝ)=((Zac 2/2:ℝ)^(q+1):ℂ):=by
      push_cast
      rw [pow_succ]
    simp_rw [hp]
    rw [Cu]
    have he:=(balancedSnocBitsEquiv q).sum_comp (fun y=>((Zac 2/2:ℝ)^(q+1):ℂ) • ak y)
    rw [Zbx] at he
    exact he
end
section
open Matrix
open scoped Matrix ComplexConjugate
end
section
open Matrix
open scoped Matrix ComplexConjugate
lemma K8 {a b c:ℕ} (C:Circuit b c) (h:a ≤ b):
    inputEmbedding (lX C h)=inputEmbedding C*aa (aZ a b h):=by
  rw [w_ C,w_,inclusion_mul_inclusion]
  congr 1
  apply ZbT
  intro x
  funext i
  change (if hi:i.val < a then x ⟨i.val,hi⟩ else false)=
    (if hi:i.val < b then aZ a b h x ⟨i.val,hi⟩ else false)
  by_cases hb:i.val < b
  · simp only [dif_pos hb,aZ,Zas]
  · have ha:¬i.val < a:=by omega
    simp only [dif_neg hb,dif_neg ha]
lemma NI {a b c:ℕ} (C:Circuit b c) (h:a ≤ b) (X:Op (Bits C.wires)):
    discard (lX C h) X=discard C X:=rfl
lemma NJ {a b c:ℕ} (C:Circuit b c) (h:a ≤ b) (X:Op (Bits a)):
    circuitChannel (lX C h) X=
      circuitChannel C (aa (aZ a b h)*X*(aa (aZ a b h))ᴴ):=by
  dsimp only [circuitChannel]
  rw [K8,NI]
  change discard C ((circuitUnitary C*(inputEmbedding C*aa (aZ a b h)))*X*
      (circuitUnitary C*(inputEmbedding C*aa (aZ a b h)))ᴴ)=_
  simp only [ZaN,Zad]
lemma GC {a b:ℕ} (C:Circuit b b) (h:a ≤ b)
    (ho:∀ i,(C.output i).val=i.val) (V:Op (Bits b))
    (hC:circuitUnitary C*inputEmbedding C=inputEmbedding C*V) (X:Op (Bits a)):
    circuitChannel (lX C h) X=
      (V*aa (aZ a b h))*X*(V*aa (aZ a b h))ᴴ:=by
  rw [NJ,PG C ho V hC]
  simp only [ZaN,Zad]
end
section
open Matrix
open scoped Matrix ComplexConjugate
lemma X1 {a q:ℕ} (i:aS (fZ a q)):i.val.val < a:=by
  by_contra hn
  have hi:a ≤ i.val.val:=by omega
  let j:Fin q:=⟨i.val.val-a,by have hh:=i.val.isLt;omega⟩
  apply i.property j
  apply Zak
  dsimp only [fZ,Zas,Zdr,j]
  omega
lemma T2 {a q:ℕ} (y:Bits (a+q)) (x:Bits a):
    (fun i:aS (fZ a q)=>y i.val)=
      (fun i:aS (fZ a q)=>aZ a (a+q) (by omega) x i.val) ↔
        (fun i:Fin a=>y (i.castAdd q))=x:=by
  constructor
  · intro h
    funext j
    have hj:∀ k:Fin q,fZ a q k≠j.castAdd q:=by
      intro k he
      have hh:=congrArg ZaV he
      change a+k.val=j.val at hh
      have hj:=j.isLt
      omega
    have hh:=congrFun h ⟨j.castAdd q,hj⟩
    simpa only [aZ,Zas,Zei,dif_pos j.isLt] using hh
  · intro h
    funext i
    have hi:=X1 i
    have he:i.val=(⟨i.val.val,hi⟩:Fin a).castAdd q:=Zak rfl
    rw [he]
    have hh:=congrFun h ⟨i.val.val,hi⟩
    simpa only [aZ,Zas,Zei,dif_pos hi] using hh
lemma Rf (a q:ℕ) (y:Bits (a+q)) (x:Bits a):
    n5 a q y x=
      if (fun i:Fin a=>y (i.castAdd q))=x then ((Zac 2/2:ℝ):ℂ)^q else 0:=by
  rw [n5,wG]
  dsimp only [ZaY,id_eq]
  rw [jb]
  have hs:(fun j:Fin q=>aZ a (a+q) (by omega) x (fZ a q j))=fun _=>false:=by
    funext j
    change (if h:a+j.val < a then x ⟨a+j.val,h⟩ else false)=false
    rw [dif_neg (by omega)]
  simp only [hs,T2]
  have hz:=congrFun (QT q) (fun j=>y (fZ a q j))
  rw [matrix_mulVec_basisColumn] at hz
  dsimp only at hz
  simpa only [rb,Complex.ofReal_pow] using congrArg
    (fun z:ℂ=>if (fun i:Fin a=>y (i.castAdd q))=x then z else 0) hz
end
section
open Matrix
end
section
open Matrix
open BooleanPrograms
end
section
end
section
open Matrix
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
end
section
open Matrix
end
section
open Matrix
open QAlgorithms.Papers.Independent.Renew46.P26 BooleanPrograms
attribute [-simp] Fin.natAdd_eq_addNat BooleanPrograms.bool_false BooleanPrograms.bool_true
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
end
section
open BooleanPrograms QAlgorithms.Papers.Independent.Renew46.P26
end
section
open Matrix
open scoped Matrix ComplexConjugate
open BooleanPrograms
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
end
section
open QAlgorithms.Papers.Independent.Renew46.P26
end
section
open QAlgorithms.Papers.Independent.Renew46.P26
end
section
open QAlgorithms.Papers.Independent.Renew46.P26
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
set_option maxHeartbeats 800000
open Matrix
open scoped Matrix ComplexConjugate
lemma C3 {ι:Type} {F N m r:ι → ℕ}
    (hF:∀ x,1 ≤ F x) (hN:NaturalPolynomialBound F N) (hm:NaturalPolynomialBound F m)
    (hr:NaturalPolynomialBound F r):
    NaturalPolynomialBound F (fun x=> oI (N x) (m x) (r x)):=by
  have hI:=Bw hF hN hm hr
  have hq:NaturalPolynomialBound F (fun x=> qubits (m x)):=hm.xE
  have hW:=wR hF hN hq
  unfold oI
  with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
end
section
set_option maxHeartbeats 800000
open Matrix
open scoped Matrix ComplexConjugate ENNReal
end
section
end
section
open BooleanPrograms
end
section
open QAlgorithms.Papers.Independent.Renew46.P26
end
section
open QAlgorithms.Papers.Independent.Renew46.P26 BooleanPrograms
end
section
end
section
set_option maxHeartbeats 600000
open QAlgorithms.Papers.Independent.Renew46.P26 BooleanPrograms
end
section
open QAlgorithms.Papers.Independent.Renew46.P26 BooleanPrograms
end
section
open QAlgorithms.Papers.Independent.Renew46.P26
end
section
open QAlgorithms.Papers.Independent.Renew46.P26
end
section
open QAlgorithms.Papers.Independent.Renew46.P26
end
section
open QAlgorithms.Papers.Independent.Renew46.P26
end
section
open Matrix
open scoped Matrix ComplexConjugate
end
section
set_option maxHeartbeats 800000
open Matrix
open scoped Matrix ComplexConjugate
open BooleanPrograms
end
section
set_option maxHeartbeats 600000
open Matrix
open scoped Matrix ComplexConjugate
end
section
end
section
set_option maxHeartbeats 800000
end
section
set_option maxHeartbeats 1600000
open Matrix
open scoped Matrix ComplexConjugate
open BooleanPrograms
end
section
open Matrix
open scoped Matrix ComplexConjugate
end
section
set_option maxHeartbeats 1200000
open Matrix
open scoped Matrix ComplexConjugate
open BooleanPrograms
end
section
set_option maxHeartbeats 800000
open Matrix
open scoped Matrix ComplexConjugate
lemma Dp {ι:Type} {F N m r:ι → ℕ}
    (hF:∀ x,1 ≤ F x) (hN:NaturalPolynomialBound F N) (hm:NaturalPolynomialBound F m)
    (hr:NaturalPolynomialBound F r):
    NaturalPolynomialBound F (fun x=> lk (N x) (m x) (r x)):=by
  have hq:NaturalPolynomialBound F (fun x=> qubits (m x)):=hm.xE
  have hW:=wR hF hN hq
  have hp:NaturalPolynomialBound F (fun x=> r x+
      (ao (N x) (qubits (m x))+2)*(2*N x)):=by with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
  have hQ:=C3 hF hN hm hp
  have hC:=yx hF hN hq
  unfold lk n3
  with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
end
section
open Matrix
open BooleanPrograms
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
end
section
open BooleanPrograms
lemma xY {n r:ℕ} (x:Bits (n*r)):
    fk (iB x) (b6 x)=x:=by
  apply lu
  intro i
  rw [ud,wordSortedEncoding_row,Zbu]
end
section
open BooleanPrograms
end
section
lemma UT {I:Type} [Fintype I] {d M:ℕ} (index:I ↪ Fin M) (label:I → Fin d)
    (f:Fin d → ℕ):(∑ j:Fin (Zaa I),f (r5 index label j))=∑ i:I,f (label i):=by
  exact (uE index label).symm.sum_comp (fun i=> f (label i))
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
end
section
open BooleanPrograms
end
section
open BooleanPrograms
end
section
open BooleanPrograms
end
section
open BooleanPrograms
attribute [-simp] Fin.natAdd_eq_addNat
end
section
open BooleanPrograms
end
section
attribute [-simp] Fin.natAdd_eq_addNat BooleanPrograms.bool_false BooleanPrograms.bool_true
end
section
open BooleanPrograms
end
section
open BooleanPrograms
end
section
open Matrix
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
end
section
open Matrix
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
lemma list_ofFn_cut {A:Type} {s N:ℕ} (hs:s ≤ N) (f:Fin s → A) (c:A):
    ZbF (fun i:Fin N=>if hi:i.val < s then f ⟨i.val,hi⟩ else c)=
      ZbF f++List.replicate (N-s) c:=by
  apply List.ext_getElem
  · simp only [ZdW,ZbP,List.length_replicate]
    omega
  · intro i hi hj
    simp only [List.getElem_ofFn]
    rw [List.getElem_append]
    by_cases his:i < s
    · simp only [ZdW,his,dif_pos,List.getElem_ofFn]
    · simp only [ZdW,his,dif_neg (id:¬False),List.getElem_replicate]
lemma Hp {lam nu:YoungDiagram} (p:aT lam)
    (h:Zaw lam nu) (hs:lam.cells.card < nu.cells.card):
    ZbF (aG (.snoc p h hs))=
      ZbF (aG p)++List.replicate (nu.cells.card-lam.cells.card) (a5 p).length:=
  list_ofFn_cut hs.le (aG p) (a5 p).length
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
lemma VR {lam mu nu:YoungDiagram} (p:aT lam)
    (hnu:Zaw lam nu) (ab1:lam.cells.card < nu.cells.card)
    (hmu:Zaw lam mu):
    ∃ q:aT mu,u9 (.snoc p hnu ab1) q:=by
  by_cases hs:lam.cells.card < mu.cells.card
  · exact ⟨.snoc p hmu hs,.shorten p hnu ab1 hmu hs⟩
  · have Tm:mu.cells.card ≤ lam.cells.card:=by omega
    have he:lam=mu:=ZcH (Zga hmu.1 Tm)
    subst mu
    exact ⟨p,.finish p hnu ab1⟩
end
section
open QAlgorithms.Papers.Independent.Renew46.P26
lemma Yv {nu:YoungDiagram} (p:aT nu) (i:Fin nu.cells.card):
    bW p i ≤ nu:=by
  induction p with
  | empty=>exact Zdw i
  | @snoc lam nu p h hs ih=>
    dsimp only [bW]
    split_ifs with hi
    · exact (ih ⟨i.val,hi⟩).trans h.1
    · exact h.1
lemma Xt {lam nu:YoungDiagram} (p:aT lam)
    (h:Zaw lam nu) (hs:lam.cells.card < nu.cells.card)
    (hpos:0 < nu.cells.card):
    bW (.snoc p h hs) ⟨nu.cells.card-1,by omega⟩=lam:=by
  dsimp only [bW]
  rw [dif_neg (by omega)]
lemma Xs {mu nu:YoungDiagram} {p:aT nu} {q:aT mu}
    (hp:u9 p q) (he:YoungEdge mu nu) (j:Fin mu.cells.card):
    bW q j=bW p (Zaz (by have hc:=fK he;omega) j):=by
  cases hp with
  | shorten p hnu ab1 hmu ab2=>
    simp only [bW,Zdb]
  | finish p h hs=>
    simp only [bW,Zdb,dif_pos j.isLt]
end
section
lemma IC {lam nu:YoungDiagram} (p:aT lam)
    (h:Zaw lam nu) (hs:lam.cells.card < nu.cells.card) (t:ℕ)
    (ht:t ≤ (a5 p).length):
    fB (ez (.snoc p h hs)) t=
      fB (ez p) t:=by
  apply ZcH
  ext c
  change c ∈ fB (ez (.snoc p h hs)) t ↔
    c ∈ fB (ez p) t
  rw [k7,k7]
  by_cases hc:c ∈ lam
  · have hn:=h.1 hc
    simp only [hc,hn,true_and]
    rw [oF,if_pos hc]
  · constructor
    · intro hh
      have hl:=hh.2
      rw [oF,if_neg hc,if_pos hh.1] at hl
      omega
    · intro hh
      exact Zcb (hc hh.1)
lemma SJ {nu:YoungDiagram} (p:aT nu) (i:Fin nu.cells.card):
    bW p i=fB (ez p) (aG p i):=by
  induction p with
  | empty=> exact Zdw i
  | @snoc lam nu p h hs ih=>
    by_cases hi:i.val < lam.cells.card
    · change (if hj:i.val < lam.cells.card then bW p ⟨i.val,hj⟩ else lam)=_
      rw [dif_pos hi]
      have hc:aG (.snoc p h hs) i=aG p ⟨i.val,hi⟩:=dif_pos hi
      rw [hc,IC p h hs _ (dt p ⟨i.val,hi⟩).le]
      exact ih ⟨i.val,hi⟩
    · have hb:bW (.snoc p h hs) i=lam:=dif_neg hi
      have hc:aG (.snoc p h hs) i=(a5 p).length:=dif_neg hi
      rw [hb,hc,stripChainTableau_previous_shape]
end
section
lemma Mh {nu:YoungDiagram} {t d:ℕ} (e:Fin t ↪o Fin d)
    (T:BoundedSemistandard nu t) (j:Fin t):
    fB (eJ e T).val (e j).val=
      fB T.val j.val:=by
  apply ZcH
  ext c
  change c ∈ fB (eJ e T).val (e j).val ↔
    c ∈ fB T.val j.val
  rw [k7,k7]
  by_cases hc:c ∈ nu
  · simp only [hc,true_and]
    change (boundedSemistandardCells (eJ e T) ⟨c,hc⟩).val < (e j).val ↔
      (boundedSemistandardCells T ⟨c,hc⟩).val < j.val
    rw [congrFun (qc e T) ⟨c,hc⟩]
    exact e.lt_iff_lt
  · simp only [hc,false_and]
lemma IE {nu:YoungDiagram} {d:ℕ} (p:aT nu)
    (e:Fin (a5 p).length ↪o Fin d) (i:Fin nu.cells.card):
    bW p i=fB (eJ e (dw p)).val
      (ey p e i).val:=by
  rw [ey,Mh]
  exact SJ p i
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
end
section
open BooleanPrograms QAlgorithms.Papers.Independent.Renew46.P26
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma yL {n q:ℕ} (hq:n ≤ 2^q) (T:YoungTableau n)
    (t:ℕ) (ht:t ≤ n) (c:ℕ×ℕ) (hc:c.1 < 2^q ∧ c.2 < 2^q):
    se t c (bb q T)=decide (c∈(tableauShape (aQ T t ht)).cells):=by
  have acy (j:Fin n):
      mZ (fun k=> bb q T (finProdFinEquiv (j,k))) (eh q c)=decide (T.val j=c):=by
    apply Bool.eq_iff_iff.mpr
    simp only [kR,decide_eq_true_eq]
    have he:(fun k=> bb q T (finProdFinEquiv (j,k)))=eh q (T.val j):=by
      funext k;exact gT T j k
    rw [he]
    constructor
    · exact naturalCellBits_injective
        ⟨(fj T j).1.trans_le hq,(fj T j).2.trans_le hq⟩ hc
    · intro h;rw [h]
  simp only [se,acy]
  by_cases he:∃ j:Fin n,j.val < t ∧ T.val j=c
  · obtain ⟨j,hjt,hjc⟩:=he
    have ZF:∀ k:Fin n,decide (k.val < t)*decide (T.val k=c)=if k=j then true else false:=by
      intro k
      by_cases hk:k=j
      · subst k;simp [hjt,hjc,f2,dY]
      · have hc':T.val k≠c:=fun hh=> hk (T.property.1 (hh.trans hjc.symm))
        simp [hk,hc',f2,dY]
    rw [show (∑ j:Fin n,decide (j.val < t)*decide (T.val j=c))=true by simp only [ZF,dY,Zcg,Zat,if_true]]
    symm
    apply decide_eq_true
    exact Finset.mem_image.mpr ⟨⟨j.val,hjt⟩,Zat _,hjc⟩
  · have ZF:∀ j:Fin n,decide (j.val < t)*decide (T.val j=c)=false:=by
      intro j
      by_cases hj:j.val < t
      · have hjc:T.val j≠c:=fun hh=> he ⟨j,hj,hh⟩
        simp [hjc,dY]
      · simp [hj,dY]
    simp only [ZF,dY,Zbh]
    symm
    apply decide_eq_false
    intro hm
    obtain ⟨j,hj,heq⟩:=Finset.mem_image.mp hm
    exact he ⟨⟨j.val,j.isLt.trans_le ht⟩,j.isLt,heq⟩
end
section
open BooleanPrograms QAlgorithms.Papers.Independent.Renew46.P26
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
end
section
open BooleanPrograms QAlgorithms.Papers.Independent.Renew46.P26
lemma Bh {n q:ℕ} (hq:n ≤ 2^q) (T:YoungTableau n):
    ld q (bb q T)=gu T:=by
  funext c
  cases c with
  | inl c=>
    obtain ⟨j,c⟩:=c
    obtain ⟨⟨a,b⟩,rfl⟩:=(finProdFinEquiv:Fin (j.val+1)×Fin (j.val+1) ≃ _).surjective c
    simp only [ld,Zah]
    rw [yL hq T j.val (by omega) (a.val,b.val)
      ⟨a.isLt.trans_le (Zbk j.isLt |>.trans hq),b.isLt.trans_le (Zbk j.isLt |>.trans hq)⟩]
    simp only [gu,al,Zah]
    rfl
  | inr c=>
    obtain ⟨j,c⟩:=c
    obtain ⟨⟨a,b⟩,rfl⟩:=(finProdFinEquiv:Fin (j.val+1)×Fin (j.val+1) ≃ _).surjective c
    simp only [ld,Zah]
    rw [yL hq T (j.val+1) (by omega) (a.val,b.val)
      ⟨a.isLt.trans_le (Zbk j.isLt |>.trans hq),b.isLt.trans_le (Zbk j.isLt |>.trans hq)⟩]
    simp only [gu,al,Zah]
    rfl
end
section
open BooleanPrograms QAlgorithms.Papers.Independent.Renew46.P26
lemma L6 {n q:ℕ} (hq:n ≤ 2^q) (T:YoungTableau n):
    ni q (ld q (bb q T))=bb q T:=by
  rw [Bh hq T,tableauFourierRecover_pack]
end
section
open BooleanPrograms QAlgorithms.Papers.Independent.Renew46.P26
lemma KK {n r q:ℕ} (beta:Bits (n*r)) (Q R:YoungTableau n):
    (fun i=> ga (q:=q) beta Q R (b2 n r q i))=bb q Q:=by
  funext i
  obtain ⟨⟨a,b⟩,rfl⟩:=(finProdFinEquiv:Fin n×Fin (q+q) ≃ _).surjective i
  simp only [ga,b2,Zas,
    hZ,Zah,qH,l9,
    gb,ZaQ,ZaP,bu,a_,
    dif_pos a.isLt,gT]
lemma Hc {n r q:ℕ} (beta:Bits (n*r)) (Q Q' R:YoungTableau n):
    (fun j:aS (b2 n r q)=> ga beta Q R j.val)=
      (fun j:aS (b2 n r q)=> ga beta Q' R j.val):=by
  funext j
  obtain ⟨w,hw⟩:=(Zaf (o9 n r q)).surjective j.val
  have hnot:∀ i,hZ i≠w:=by
    intro i hi
    exact j.property i (by change Zaf _ (hZ i)=j.val;rw [hi,hw])
  rw [← hw]
  unfold ga
  rw [l9,l9]
  rcases w with i|(i|(i|(i|(v|i))))
  · rfl
  · rfl
  · rfl
  · simp only [gb,ZaQ,ZaP,bu,a_]
  · rcases v with p|(p|(p|(p|p)))
    · exact (hnot (finProdFinEquiv p) (by simp only [hZ,Zah,qH])).elim
    all_goals simp only [gb,ZaQ,ZaP,bu,a_]
  · rfl
lemma Ox {n r q:ℕ} (beta:Bits (n*r)) (Q R:YoungTableau n):
    aU (b2 n r q) (ga beta Q R)=
      (bb q Q,
        fun j:aS (b2 n r q)=> ga beta R R j.val):=by
  apply ZaA
  · exact KK beta Q R
  · exact Hc beta Q R R
end
section
lemma Ke {B:ℕ}
    (x y:Fin B → ℝ) (i:Fin B):
    |interlacingTransitionWeight x y i|=
      (∏ j:Fin B,|y j-x i|)/(∏ j ∈ Finset.univ.erase i,|x j-x i|):=by
  unfold interlacingTransitionWeight
  simp only [abs_div,Finset.abs_prod]
lemma Z0 (a b:ℕ):(Nat.dist a b:ℝ)=|(a:ℝ)-(b:ℝ)|:=by
  rcases le_total a b with hab|hba
  · rw [Nat.dist_eq_sub_of_le hab,ZcO hab,abs_of_nonpos (by exact sub_nonpos.mpr (by exact_mod_cast hab))]
    ring
  · rw [Nat.dist_eq_sub_of_le_right hba,ZcO hba,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hba))]
lemma interlacingIntegerDenominator_pos {a:Type*} [Fintype a] (x:a → ℕ)
    (hx:Zcd x) (i:a):0 < dO x i:=by
  apply ZdT
  intro j hj
  exact Nat.pos_of_ne_zero (fun hh=>(Finset.mem_erase.mp hj).1 (hx (Nat.eq_of_dist_eq_zero hh)))
lemma O_ {B:ℕ} (x y:Fin B → ℕ) (i:Fin B)
    (hw:0 ≤ interlacingTransitionWeight (fun j=>(x j:ℝ)) (fun j=>(y j:ℝ)) i):
    (iP x y i:ℝ)/(dO x i:ℝ)=
      interlacingTransitionWeight (fun j=>(x j:ℝ)) (fun j=>(y j:ℝ)) i:=by
  rw [← abs_of_nonneg hw,Ke]
  unfold iP dO
  simp only [Nat.cast_prod,Z0]
  congr 1
  apply ZeJ
  · ext j
    simp only [Zdo]
  · intro j _
    rfl
end
section
lemma xM (lam:YoungDiagram) (i:ℕ):lam.rowLen i ≤ lam.cells.card:=by
  let f:Fin (lam.rowLen i) → {c:ℕ×ℕ // c∈lam.cells}:=fun j=>
    ⟨(i,j.val),YoungDiagram.mem_iff_lt_rowLen.mpr j.isLt⟩
  have hi:Zcd f:=by
    intro j k he
    exact Zak (congrArg (fun c:{c:ℕ×ℕ // c∈lam.cells}=> c.val.2) he)
  simpa only [Zan,ZdI] using ZfG f hi
lemma xx (B:ℕ) (lam:YoungDiagram) (hB:lam.cells.card ≤ B) (i:Fin B):
    (bC B lam i:ℝ)=cp lam i+(B:ℝ):=by
  have hh:lam.rowLen i.val ≤ B+i.val:=(xM lam i.val).trans (by omega)
  unfold bC cp bR
  rw [ZcO hh,Zcw]
  ring
lemma E4 (B:ℕ) (lam:YoungDiagram) (hB:lam.cells.card ≤ B):
    Zcd (bC B lam):=by
  intro i j he
  have heR:=congrArg (fun z:ℕ=> (z:ℝ)) he
  rw [xx B lam hB i,xx B lam hB j] at heR
  exact (wS lam B).injective (add_right_cancel heR)
lemma D9 {F:Type} [Field F] {B:ℕ}
    (x y:Fin B → F) (c:F) (i:Fin B):
    interlacingTransitionWeight (fun j=>x j+c) (fun j=>y j+c) i=interlacingTransitionWeight x y i:=by
  unfold interlacingTransitionWeight
  simp only [add_sub_add_right_eq_sub]
lemma zz {lam nu:YoungDiagram}
    (h:Zaw lam nu) (B:ℕ) (hB:nu.cells.card ≤ B) (i:Fin B):
    (iP (bC B nu) (bC B lam) i:ℝ)/
      (dO (bC B nu) i:ℝ)=bx lam nu B i:=by
  have hl:lam.cells.card ≤ B:=(Zby h.1).trans hB
  have hx:(fun j:Fin B=> (bC B nu j:ℝ))=
      fun j=>cp nu j+(B:ℝ):=funext (xx B nu hB)
  have hy:(fun j:Fin B=> (bC B lam j:ℝ))=
      fun j=>cp lam j+(B:ℝ):=funext (xx B lam hl)
  have he:interlacingTransitionWeight (fun j:Fin B=> (bC B nu j:ℝ))
      (fun j:Fin B=> (bC B lam j:ℝ)) i=bx lam nu B i:=by
    rw [hx,hy,D9]
    rfl
  exact (O_ _ _ i (he.symm ▸ w7 h B i)).trans he
end
section
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma EJ {B:ℕ} (lam:YoungDiagram) (hB:lam.cells.card ≤ B) (i:Fin B):
    pr (diagramHookGrid B lam) i=lam.rowLen i.val:=by
  unfold pr
  rw [rz,← Finset.card_range (lam.rowLen i.val)]
  apply Zfj (fun j _=>j.val)
  · intro j hj
    apply Finset.mem_range.mpr
    have hm:(i.val,j.val)∈lam.cells:=by
      simpa only [ZdF,Zat,true_and,diagramHookGrid,decide_eq_true_eq] using hj
    exact YoungDiagram.mem_iff_lt_rowLen.mp hm
  · intro j hj k hk he
    exact Zak he
  · intro j hj
    have hrow:j < lam.rowLen i.val:=Finset.mem_range.mp hj
    have hlen:lam.rowLen i.val ≤ B:=(xM lam i.val).trans hB
    refine ⟨⟨j,by omega⟩,?_,rfl⟩
    simp only [ZdF,Zat,true_and,diagramHookGrid,decide_eq_true_eq]
    exact YoungDiagram.mem_iff_lt_rowLen.mpr hrow
lemma KZ {B:ℕ} (lam:YoungDiagram) (hB:lam.cells.card ≤ B) (i:Fin B):
    r4 (diagramHookGrid B lam) i=bC B lam i:=by
  unfold r4 bC
  rw [EJ lam hB]
end
section
lemma ET {a:Type*} [Fintype a] (N D:a → ℕ)
    (hD:∀ i,0 < D i) (i:a):
    (i8 N D i:ℝ)=(∏ j:a,(D j:ℝ))*((N i:ℝ)/(D i:ℝ)):=by
  have hn:(D i:ℝ)≠0:=by exact_mod_cast ZdO (hD i)
  have hp:=Zee ZbI (fun j:a=> (D j:ℝ)) (Zat i)
  unfold i8
  push_cast
  rw [← hp]
  field_simp
lemma GD {a:Type*} [Fintype a] (N D:a → ℕ)
    (hD:∀ i,0 < D i) (k:ℝ) (hk:0 < k)
    (hs:(∑ i:a,(N i:ℝ)/(D i:ℝ))=k):
    0 < ∑ i:a,i8 N D i ∧
      ∀ i:a,(i8 N D i:ℝ)/((∑ j:a,i8 N D j:ℕ):ℝ)=
        (N i:ℝ)/(D i:ℝ)/k:=by
  have hp:0 < ∏ j:a,(D j:ℝ):=ZdT (by intro j _;exact_mod_cast hD j)
  have hsum:((∑ j:a,i8 N D j:ℕ):ℝ)=(∏ j:a,(D j:ℝ))*k:=by
    rw [Nat.cast_sum]
    simp only [ET N D hD]
    rw [← ZaM,hs]
  refine ⟨by exact_mod_cast (show (0:ℝ) < ((∑ j:a,i8 N D j:ℕ):ℝ) by rw [hsum];exact mul_pos hp hk),?_⟩
  intro i
  rw [hsum,ET N D hD]
  field_simp
end
section
lemma x9 {lam nu:YoungDiagram}
    (h:Zaw lam nu) (B:ℕ) (hB:0 < B) (hn:nu.cells.card ≤ B)
    (hk:lam.cells.card < nu.cells.card):
    0 < ∑ i:Fin B,j4 lam nu B i ∧
      ∀ i:Fin B,(j4 lam nu B i:ℝ)/
        ((∑ j:Fin B,j4 lam nu B j:ℕ):ℝ)=
          av lam nu B i:=by
  have hD:∀ i:Fin B,0 < dO (bC B nu) i:=
    interlacingIntegerDenominator_pos _ (E4 B nu hn)
  have hgap:0 < (nu.cells.card:ℝ)-(lam.cells.card:ℝ):=sub_pos.mpr (by exact_mod_cast hk)
  have hsum:(∑ i:Fin B,
      (iP (bC B nu) (bC B lam) i:ℝ)/
        (dO (bC B nu) i:ℝ))=
          (nu.cells.card:ℝ)-(lam.cells.card:ℝ):=by
    simp only [zz h B hn]
    exact Bv h B hB ((Zby h.1).trans hn) hn
  have hh:=GD
    (iP (bC B nu) (bC B lam))
    (dO (bC B nu)) hD _ hgap hsum
  refine ⟨hh.1,?_⟩
  intro i
  exact (hh.2 i).trans (congrArg (fun x:ℝ=> x/((nu.cells.card:ℝ)-(lam.cells.card:ℝ)))
    (zz h B hn i))
end
section
open BooleanPrograms
lemma AM {B:ℕ} (lam nu:YoungDiagram)
    (hl:lam.cells.card ≤ B) (hn:nu.cells.card ≤ B) (i:Fin B):
    fP (Zbd (diagramHookGrid B lam) (diagramHookGrid B nu)) i=
      j4 lam nu B i:=by
  have hx:mi (Zbd (diagramHookGrid B lam) (diagramHookGrid B nu))=bC B nu:=
    funext (KZ nu hn)
  have hy:vY (Zbd (diagramHookGrid B lam) (diagramHookGrid B nu))=bC B lam:=
    funext (KZ lam hl)
  unfold fP j4
  rw [hx,hy]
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
lemma US {lam nu:YoungDiagram}
    (h:Zaw lam nu) (B:ℕ) (hB:0 < B) (hn:nu.cells.card ≤ B)
    (hk:lam.cells.card < nu.cells.card) (i:Fin B):
    dk (fP (Zbd (diagramHookGrid B lam) (diagramHookGrid B nu))) i=
      (Zac (av lam nu B i):ℂ):=by
  have hl:lam.cells.card ≤ B:=(Zby h.1).trans hn
  have hnorm:=(x9 h B hB hn hk).2 i
  unfold dk
  simp only [AM lam nu hl hn]
  rw [hnorm]
lemma Mb {lam nu:YoungDiagram}
    (h:Zaw lam nu) (B:ℕ) (hB:0 < B) (hn:nu.cells.card ≤ B)
    (hk:lam.cells.card < nu.cells.card):
    (rm B hB (Zbd (diagramHookGrid B lam) (diagramHookGrid B nu)):Op (Bits (qubits B+1))) *ᵥ
      ak (fun _=>false)=
      ∑ i:Fin B,(Zac (av lam nu B i):ℂ) • ak (aM B i):=by
  have hl:lam.cells.card ≤ B:=(Zby h.1).trans hn
  have hpos:0 < ∑ i:Fin B,fP (Zbd (diagramHookGrid B lam) (diagramHookGrid B nu)) i:=by
    simpa only [AM lam nu hl hn] using (x9 h B hB hn hk).1
  have hh:=encodedNaturalPreparationUnitary_sum B hB
    (fP (Zbd (diagramHookGrid B lam) (diagramHookGrid B nu))) hpos
  simpa only [rm,US h B hB hn hk] using hh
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
lemma xC (hF:∀ x,1 ≤ F x) (hn:NaturalPolynomialBound F n):
    NaturalPolynomialBound F (fun x=>dM (n x)):=by
  unfold dM
  with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
lemma De (hF:∀ x,1 ≤ F x)
    (hn:NaturalPolynomialBound F n) (hL:NaturalPolynomialBound F L):
    NaturalPolynomialBound F (fun x=>lg (n x) (L x)):=by
  have hw:=wL hF hL
  unfold lg
  with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
lemma Bk (hF:∀ x,1 ≤ F x)
    (hn:NaturalPolynomialBound F n) (hL:NaturalPolynomialBound F L):
    NaturalPolynomialBound F (fun x=>jA (n x) (L x)):=by
  have hw:=wL hF hL
  have hc:=De hF hn hL
  unfold jA
  with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
lemma A6 (hF:∀ x,1 ≤ F x) (hn:NaturalPolynomialBound F n):
    NaturalPolynomialBound F (fun x=>pK (n x)):=by
  have hL:=xC hF hn
  have hc:=Bk hF hn hL
  have hN:NaturalPolynomialBound F (fun x=>(n x+1)*n x):=by with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
  have hp:=zP hF hN hL
  unfold pK
  with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
lemma A5 (hF:∀ x,1 ≤ F x) (hn:NaturalPolynomialBound F n):
    NaturalPolynomialBound F (fun x=>m2 (n x)):=by
  have hL:=xC hF hn
  have hc:=A6 hF hn
  have hp:=zP hF hn hL
  unfold m2 tu
  with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
lemma BA (hF:∀ x,1 ≤ F x) (hn:NaturalPolynomialBound F n):
    NaturalPolynomialBound F (fun x=>dU (n x)):=by
  have hq:=hn.xE
  unfold dU qubits
  with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
lemma Cz (hF:∀ x,1 ≤ F x)
    (hn:NaturalPolynomialBound F n) (hr:NaturalPolynomialBound F r):
    NaturalPolynomialBound F (fun x=>rn (n x) (r x)):=by
  have hL:=xC hF hn
  have hs:=A5 hF hn
  have hW:=BA hF hn
  have ha:NaturalPolynomialBound F (fun x=>n x*n x+n x*n x):=by with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
  have hq:NaturalPolynomialBound F (fun x=>qubits (n x)):=hn.xE
  have hp:NaturalPolynomialBound F (fun x=>r x+(dU (n x)+2)*(n x-1)):=by with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
  have hc:=w9 hF ha hq hL hs hs hp
  unfold rn
  with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
end
section
open BooleanPrograms
lemma IB {B q:ℕ} (lam:YoungDiagram) (hB:lam.cells.card ≤ B)
    (i:Fin B) (hq:B < 2^q):
    af (g2
      (Zbd (diagramHookGrid B lam) (fun t:Fin q=>Zay i.val t.val)))=lam.rowLen i.val:=by
  unfold g2
  simp only [ZaP]
  rw [Uc _ i hq.le]
  change af (fun t:Fin q=>Zay (pr (diagramHookGrid B lam) i) t.val)=_
  rw [EJ lam hB,dL]
  exact ((xM lam i.val).trans hB).trans_lt hq
lemma Ma {B q:ℕ} (lam:YoungDiagram) (hB:lam.cells.card ≤ B)
    (i:Fin B) (hq:B < 2^q) (hi:0 < lam.rowLen i.val):
    af (ma
      (Zbd (diagramHookGrid B lam) (fun t:Fin q=>Zay i.val t.val)))=lam.rowLen i.val-1:=by
  let x:=Zbd (diagramHookGrid B lam) (fun t:Fin q=>Zay i.val t.val)
  have hr:af (g2 x)=lam.rowLen i.val:=IB lam hB i hq
  have h1:1 < 2^q:=by have hb:=i.isLt;omega
  have hc:af (au q 1)=1:=bL h1
  have hh:=WordOp.xj .subtract (g2 x) (au q 1) (by
    change af (au q 1) ≤ af (g2 x)
    rw [hc,hr]
    omega)
  change af (ma x)=(af (g2 x)-af (au q 1)) % 2^q at hh
  rw [hr,hc,Zbj (by have hb:=(xM lam i.val).trans hB;omega)] at hh
  exact hh
end
section
open BooleanPrograms
@[simp] lemma SF {B:ℕ} (lam nu:Bits (B*B)) (candidate row col:Bits (aC B)) (i:Fin (B*B)):
    cd lam nu candidate row col (jm B i)=lam i:=by
  simp only [cd,jm,rU]
  exact congrFun (b4 lam nu) i
@[simp] lemma L8 {B:ℕ} (lam nu:Bits (B*B)) (candidate row col:Bits (aC B)) (i:Fin (B*B)):
    cd lam nu candidate row col (j2 B i)=nu i:=by
  simp only [cd,j2,rU]
  exact congrFun (b3 lam nu) i
@[simp] lemma A4 {B:ℕ} (lam nu:Bits (B*B)) (candidate row col:Bits (aC B)) (i:Fin (aC B)):
    cd lam nu candidate row col (gE B i)=candidate i:=vq _ _ _ _ i
@[simp] lemma JR {B:ℕ} (lam nu:Bits (B*B)) (candidate row col:Bits (aC B)) (i:Fin (aC B)):
    cd lam nu candidate row col (mU B i)=row i:=rT _ _ _ _ i
@[simp] lemma JS {B:ℕ} (lam nu:Bits (B*B)) (candidate row col:Bits (aC B)) (i:Fin (aC B)):
    cd lam nu candidate row col (mV B i)=col i:=rS _ _ _ _ i
lemma XY {B:ℕ} {x y:Bits (bA B)}
    (hl:∀ i,x (jm B i)=y (jm B i))
    (hn:∀ i,x (j2 B i)=y (j2 B i))
    (hc:∀ i,x (gE B i)=y (gE B i))
    (hr:∀ i,x (mU B i)=y (mU B i))
    (hb:∀ i,x (mV B i)=y (mV B i)):x=y:=by
  apply UK
  · intro i
    refine Zao (fun j=>hl j) (fun j=>hn j) i
  · exact hc
  · exact hr
  · exact hb
lemma Rm {B:ℕ} (lam nu:Bits (B*B)) (candidate row col:Bits (aC B)):
    (fun k=>cd lam nu candidate row col (pJ B k))=ag nu candidate:=by
  funext k
  refine Zao (fun j=>?_) (fun j=>?_) k
  · simp only [pJ,ZaS,L8]
    exact (congrFun (b4 nu candidate) j).symm
  · simp only [pJ,ZaT,A4]
    exact (congrFun (b3 nu candidate) j).symm
end
section
@[simp] lemma CJ {a b N:ℕ} (j:Fin N) (i:Fin a):
    h6 a b N j (i.castAdd b)=i.castAdd (N*b):=by
  simp [h6,tY]
@[simp] lemma EV {a b N:ℕ} (j:Fin N) (i:Fin b):
    h6 a b N j (i.natAdd a)=(finProdFinEquiv (j,i)).natAdd a:=by
  simp [h6,tY]
@[simp] lemma UX {a b N:ℕ} (A:Bits a) (D:Fin N → Bits b) (i:Fin a):
    fG A D (i.castAdd (N*b))=A i:=congrFun (b4 A _) i
@[simp] lemma D8 {a b N:ℕ} (A:Bits a) (D:Fin N → Bits b) (j:Fin N) (i:Fin b):
    fG A D ((finProdFinEquiv (j,i)).natAdd a)=D j i:=by
  rw [show fG A D ((finProdFinEquiv (j,i)).natAdd a)=
    (fun k=>D (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) (finProdFinEquiv (j,i)) from
      congrFun (b3 A _) (finProdFinEquiv (j,i))]
  simp only [Zah]
lemma SX {a b N:ℕ} (A:Bits a) (D:Fin N → Bits b) (j:Fin N):
    (fun k=>fG A D (h6 a b N j k))=ag A (D j):=by
  funext k
  refine Zao (fun i=>?_) (fun i=>?_) k
  · rw [CJ,UX]
    exact (congrFun (b4 A (D j)) i).symm
  · rw [EV,D8]
    exact (congrFun (b3 A (D j)) i).symm
lemma O0 {a b N:ℕ} (A A':Bits a) (D D':Fin N → Bits b) (j:Fin N)
    (hD:∀ k,k≠j → D k=D' k):
    (fun t:aS (h6 a b N j)=>fG A D t.val)=
      (fun t:aS (h6 a b N j)=>fG A' D' t.val):=by
  funext t
  obtain ⟨k,hk⟩:=finSumFinEquiv.surjective t.val
  cases k with
  | inl i=>
    exact Zcb (t.property (i.castAdd b) ((CJ j i).trans hk))
  | inr i=>
    change i.natAdd a=t.val at hk
    obtain ⟨⟨k,l⟩,he⟩:=finProdFinEquiv.surjective i
    rw [← he] at hk
    have hkj:k≠j:=by
      intro hh
      subst k
      exact t.property (l.natAdd a) ((EV j l).trans hk)
    rw [← hk,D8,D8,hD k hkj]
end
section
open Matrix
open scoped ComplexConjugate
lemma Mn {v a b N:ℕ} (p:Fin v ≃ Fin (a+b)) (A:Bits a)
    (D:Fin N → Bits b) (j:Fin N):
    (fun k=>fG A D (jK a b N j p k))=
      (fun k=>ag A (D j) (p k)):=by
  funext k
  exact congrFun (SX A D j) (p k)
lemma IU {v a b N:ℕ} (p:Fin v ≃ Fin (a+b))
    (A A':Bits a) (D D':Fin N → Bits b) (j:Fin N) (hD:∀ k,k≠j → D k=D' k):
    (fun t:aS (jK a b N j p)=>fG A D t.val)=
      (fun t:aS (jK a b N j p)=>fG A' D' t.val):=by
  funext t
  have ht:∀ k,h6 a b N j k≠t.val:=by
    intro k he
    apply t.property (p.symm k)
    change h6 a b N j (p (p.symm k))=t.val
    rw [p.apply_symm_apply]
    exact he
  exact congrFun (O0 A A' D D' j hD) ⟨t.val,ht⟩
lemma Cd {v a b N:ℕ} {t:Type} [Fintype t]
    (p:Fin v ≃ Fin (a+b)) (j:Fin N) (U:Op (Bits v)) (A:Bits a) (D:Fin N → Bits b)
    (coeff:t → ℂ) (A':t → Bits a) (cell:t → Bits b)
    (h:U*ᵥbasisColumn (fun k=>ag A (D j) (p k))=
      ∑ l:t,coeff l • ak (fun k=>ag (A' l) (cell l) (p k))):
    aP (jK a b N j p) U*ᵥbasisColumn (fG A D)=
      ∑ l:t,coeff l • ak (fG (A' l) (Zag D j (cell l))):=by
  let e:=jK a b N j p
  let env:aS e → Bool:=fun x=>fG A D x.val
  have acr (A0:Bits a) (z:Bits b):
      aJ e env (fun k=>ag A0 z (p k))=fG A0 (Zag D j z):=by
    apply (aU e).injective
    rw [aR]
    apply ZaA
    · change (fun k=>ag A0 z (p k))=
        (fun k=>fG A0 (Zag D j z) (e k))
      rw [Mn,ZaK]
    · exact IU p A A0 D (Zag D j z) j
        (by intro k hk;rw [Zax hk])
  have hsource:aJ e env (fun k=>ag A (D j) (p k))=fG A D:=by
    simpa only [ZfT] using acr A (D j)
  rw [← hsource]
  have hh:=w6 e env U (fun k=>ag A (D j) (p k)) coeff
    (fun l k=>ag (A' l) (cell l) (p k)) h
  simpa only [acr] using hh
end
section
lemma Xr {B:ℕ} (lam nu:Bits (B*B)) (candidate row col:Bits (aC B)):
    (fun k=>ag (ag nu candidate)
      (ag lam (ag row col)) (mv B k))=
      cd lam nu candidate row col:=by
  funext k
  obtain ⟨j,rfl⟩:=(cA B).surjective k
  rcases j with (i|i)|(i|i)
  · refine Zao (fun j=>?_) (fun j=>?_) i <;>
      simp [mv,sF,rl,pL,cA,
        cd,eN,ag,cn,- ZcA]
  · simp [mv,sF,rl,pL,cA,
      cd,eN,ag,cn,- ZcA]
  · simp [mv,sF,rl,pL,cA,
      cd,eN,ag,cn,- ZcA]
  · simp [mv,sF,rl,pL,cA,
      cd,eN,ag,cn,- ZcA]
end
section
open Matrix
open scoped ComplexConjugate
open BooleanPrograms
lemma JU (B:ℕ) (nu:Bits (B*B)) (candidate:Bits (aC B)):
    jB B (ag nu candidate)=
      ma (Zbd (jJ nu) candidate):=by
  unfold jB
  congr 1
  funext c
  cases c with
  | inl c=>exact congrFun (b4 nu candidate) (finProdFinEquiv c)
  | inr j=>exact congrFun (b3 nu candidate) j
lemma Rk (B:ℕ) (i:Fin (B*B)):fA B (jm B i)=none:=by
  simp only [fA,jm,cA,sZ,Zah]
lemma SG (B:ℕ) (i:Fin (B*B)):fA B (j2 B i)=none:=by
  simp only [fA,j2,cA,sZ,Zah]
lemma JV (B:ℕ) (i:Fin (aC B)):
    fA B (gE B i)=none:=by
  simp only [fA,gE,cA,q3,Zah]
lemma Rj (B:ℕ) (i:Fin (aC B)):fA B (mU B i)=none:=by
  simp only [fA,mU,cA,t6,Zah]
lemma Rl (B:ℕ) (i:Fin (aC B)):fA B (mV B i)=some i:=by
  simp only [fA,mV,cA,t5,Zah]
lemma JW {B:ℕ} (lam nu:Bits (B*B)) (candidate row col:Bits (aC B)):
    pI B (cd lam nu candidate row col)=
      cd lam nu candidate row (fun t=>ZaG (col t)
        (jB B (ag nu candidate) t)):=by
  apply XY
  · intro i
    change bO _ _ _ _ (jm B i)=_
    simp only [bO,Rk,SF]
  · intro i
    change bO _ _ _ _ (j2 B i)=_
    simp only [bO,SG,L8]
  · intro i
    change bO _ _ _ _ (gE B i)=_
    simp only [bO,JV,A4]
  · intro i
    change bO _ _ _ _ (mU B i)=_
    simp only [bO,Rj,JR]
  · intro i
    change bO _ _ _ _ (mV B i)=_
    simp only [bO,Rl,Rm,JS]
lemma Ho (B:ℕ) (nu:YoungDiagram) (hn:nu.cells.card ≤ B)
    (i:Fin B) (hi:0 < nu.rowLen i.val):
    jB B (ag (al (diagramHookGrid B nu)) (aM B i))=
      au (aC B) (nu.rowLen i.val-1):=by
  rw [JU,p_]
  apply jV
  change af (ma (Zbd (diagramHookGrid B nu)
    (fun t:Fin (aC B)=>Zay i.val t.val)))=_
  rw [Ma nu hn i (gw B) hi,bL]
  exact ((ZcC _ _).trans ((xM nu i.val).trans hn)).trans_lt (gw B)
end
section
open Matrix
open scoped ComplexConjugate
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma V4 {N w:ℕ} (e:Fin N ↪ Bits w) (c:Fin N) (x:Bits N)
    (hx:x c=true):
    (fun j=>ZaG (mn e (e c) j) (x j))=Zag x c false:=by
  funext j
  rw [QV]
  by_cases hj:j=c
  · subst j
    simp only [decide_true,hx,ZaK]
    rfl
  · have hcj:c≠j:=Zbg hj
    simp only [hcj,decide_false,ZbO,Zax hj]
lemma Of {B:ℕ} (nu:YoungDiagram) (c:HookGrid B)
    (hc:n0 nu (c.1.val,c.2.val)):
    diagramHookGrid B (cD nu (c.1.val,c.2.val) hc)=
      Zag (diagramHookGrid B nu) c false:=by
  funext d
  by_cases hd:d=c
  · subst d
    simp only [ZaK,diagramHookGrid,cD,Zdo,ne_eq,not_true_eq_false,false_and,decide_false]
  · rw [Zax hd]
    have abJ:(d.1.val,d.2.val)≠(c.1.val,c.2.val):=by
      intro hh
      exact hd (ZaA (Zak (congrArg ZaU hh)) (Zak (congrArg Zbb hh)))
    simp only [diagramHookGrid,cD,Zdo,ne_eq,abJ,not_false_eq_true,true_and]
lemma Ve {B:ℕ} (x:HookGrid B → Bool) (c:HookGrid B) (b:Bool):
    al (Zag x c b)=Zag (al x) (finProdFinEquiv c) b:=by
  funext j
  by_cases hj:j=finProdFinEquiv c
  · subst j
    simp only [al,Zah,ZaK]
  · have hcj:finProdFinEquiv.symm j≠c:=by intro he;exact hj (finProdFinEquiv.symm.injective (he.trans (finProdFinEquiv.symm_apply_apply c).symm))
    simp only [al,Zax hj,Zax hcj]
end
section
open Matrix
open scoped ComplexConjugate
open BooleanPrograms
lemma TS (B:ℕ) (i:Fin (B*B)):kX B (jm B i)=none:=by
  simp only [kX,jm,cA,sZ,Zah,ZaS]
lemma UR (B:ℕ) (i:Fin (B*B)):kX B (j2 B i)=some i:=by
  simp only [kX,j2,cA,sZ,Zah,ZaT]
lemma L9 (B:ℕ) (i:Fin (aC B)):
    kX B (gE B i)=none:=by
  simp only [kX,gE,cA,q3,Zah]
lemma TT {B:ℕ} (lam nu:Bits (B*B)) (candidate row col:Bits (aC B)):
    (fun k=>cd lam nu candidate row col (qR B k))=ag row col:=by
  funext k
  refine Zao (fun j=>?_) (fun j=>?_) k
  · simp only [qR,ZaS,JR]
    exact (congrFun (b4 row col) j).symm
  · simp only [qR,ZaT,JS]
    exact (congrFun (b3 row col) j).symm
lemma L_ {B:ℕ} (lam nu:Bits (B*B)) (candidate row col:Bits (aC B)):
    nT B (cd lam nu candidate row col)=
      cd lam (fun j=>ZaG (nu j) (mn (jR B) (ag row col) j))
        candidate row col:=by
  apply XY
  · intro i
    change bO _ _ _ _ (jm B i)=_
    simp only [bO,TS,SF]
  · intro i
    change bO _ _ _ _ (j2 B i)=_
    simp only [bO,UR,L8,TT]
  · intro i
    change bO _ _ _ _ (gE B i)=_
    simp only [bO,L9,A4]
  · intro i
    change bO _ _ _ _ (mU B i)=_
    simp only [bO,stripStepGridTarget_row,JR]
  · intro i
    change bO _ _ _ _ (mV B i)=_
    simp only [bO,stripStepGridTarget_col,JS]
lemma JT {B:ℕ} (lam:Bits (B*B)) (nu:YoungDiagram)
    (c:HookGrid B) (hc:n0 nu (c.1.val,c.2.val)) (candidate:Bits (aC B)):
    nT B (cd lam (al (diagramHookGrid B nu)) candidate
      (au (aC B) c.1.val) (au (aC B) c.2.val))=
    cd lam (al (diagramHookGrid B (cD nu (c.1.val,c.2.val) hc))) candidate
      (au (aC B) c.1.val) (au (aC B) c.2.val):=by
  rw [L_]
  have he:jR B (finProdFinEquiv c)=nd (aC B) c:=by
    simp only [jR,boundedGridCellEncoding,Zas,Zah]
  have hx:al (diagramHookGrid B nu) (finProdFinEquiv c)=true:=by
    simp only [al,Zah,diagramHookGrid]
    exact decide_eq_true hc.1
  have hh:=V4 (jR B) (finProdFinEquiv c)
    (al (diagramHookGrid B nu)) hx
  rw [he] at hh
  have hgrid:(fun j=>ZaG (al (diagramHookGrid B nu) j)
      (mn (jR B) (nd (aC B) c) j))=
      al (diagramHookGrid B (cD nu (c.1.val,c.2.val) hc)):=by
    rw [Of nu c hc,Ve,← hh]
    funext j
    exact Bool.xor_comm _ _
  change cd lam (fun j=>ZaG (al (diagramHookGrid B nu) j)
      (mn (jR B) (nd (aC B) c) j)) candidate _ _=_
  rw [hgrid]
end
section
open Matrix
open scoped ComplexConjugate
lemma IA {B:ℕ} (lam nu:Bits (B*B)) (candidate row col:Bits (aC B)):
    pq B (cd lam nu candidate row col)=
      cd lam nu candidate (fun j=>ZaG (row j) (candidate j)) col:=by
  funext j
  obtain ⟨k,rfl⟩:=(cA B).surjective j
  change ja (rp (cA B) (ui B))
    (cd lam nu candidate row col) ((cA B) k)=_
  rw [zh]
  rcases k with (i|i)|(i|i) <;>
    simp only [ui,cA,cd,eN,Zah]
lemma Hn {B:ℕ} (lam nu:Bits (B*B)) (candidate row col:Bits (aC B)):
    oY B (cd lam nu candidate row col)=
      cd lam nu (fun j=>ZaG (candidate j) (row j)) row col:=by
  funext j
  obtain ⟨k,rfl⟩:=(cA B).surjective j
  change ja (rp (cA B) (tT B))
    (cd lam nu candidate row col) ((cA B) k)=_
  rw [zh]
  rcases k with (i|i)|(i|i) <;>
    simp only [tT,cA,cd,eN,Zah]
end
section
open Matrix
open scoped ComplexConjugate
open BooleanPrograms
lemma EE {lam nu:YoungDiagram}
    (h:Zaw lam nu) (B:ℕ) (hn:nu.cells.card ≤ B)
    (z:Bits (B*B)) (i:Fin B) (hi:lam.rowLen i.val < nu.rowLen i.val):
    gh B (cd z (al (diagramHookGrid B nu))
      (aM B i) (fun _=>false) (fun _=>false))=
    cd z
      (al (diagramHookGrid B (cD nu (i.val,nu.rowLen i.val-1)
        (bj h i.val hi)))) (fun _=>false)
      (au (aC B) i.val) (au (aC B) (nu.rowLen i.val-1)):=by
  have hpos:0 < nu.rowLen i.val:=by omega
  let c:HookGrid B:=(i,⟨nu.rowLen i.val-1,by have hh:=(xM nu i.val).trans hn;omega⟩)
  have hc:n0 nu (c.1.val,c.2.val):=bj h i.val hi
  dsimp only [gh,Zbi]
  rw [IA]
  simp only [ZbO]
  rw [JW]
  simp only [ZbO]
  rw [Ho B nu hn i hpos]
  rw [show aM B i=au (aC B) i.val from rfl]
  rw [JT z nu c hc,Hn]
  dsimp only [c]
  simp only [Bool.xor_self]
end
section
open Matrix
open scoped ComplexConjugate
open BooleanPrograms
lemma Rg {B:ℕ} (lam nu:HookGrid B → Bool):
    sN (ag (al lam) (al nu))=Zbd lam nu:=by
  funext c
  cases c with
  | inl c=>
    change ag (al lam) (al nu) ((finProdFinEquiv c).castAdd (B*B))=lam c
    rw [congrFun (b4 (al lam) (al nu)) (finProdFinEquiv c)]
    simp only [al,Zah]
  | inr c=>
    change ag (al lam) (al nu) ((finProdFinEquiv c).natAdd (B*B))=nu c
    rw [congrFun (b3 (al lam) (al nu)) (finProdFinEquiv c)]
    simp only [al,Zah]
lemma Nv {lam nu:YoungDiagram}
    (h:Zaw lam nu) (B:ℕ) (hB:0 < B) (hn:nu.cells.card ≤ B)
    (hk:lam.cells.card < nu.cells.card):
    (lh B hB:Op (Bits (dU B)))*ᵥ
      ak (ag
        (ag (al (diagramHookGrid B lam)) (al (diagramHookGrid B nu))) (fun _=>false))=
      ∑ i:Fin B,(Zac (av lam nu B i):ℂ) •
        ak (ag
          (ag (al (diagramHookGrid B lam)) (al (diagramHookGrid B nu))) (aM B i)):=by
  apply wV
  change (rm B hB
    (sN (ag (al (diagramHookGrid B lam)) (al (diagramHookGrid B nu)))):
      Op (Bits (qubits B+1)))*ᵥbasisColumn (fun _=>false)=_
  rw [Rg]
  exact Mb h B hB hn hk
lemma y1 {lam nu:YoungDiagram} (h:Zaw lam nu)
    (B:ℕ) (i:Fin B) (hi:¬lam.rowLen i.val < nu.rowLen i.val):
    av lam nu B i=0:=by
  have hz:bx lam nu B i=0:=
    le_antisymm (le_of_not_gt (fun hh=>hi ((x4 h B i).mp hh)))
      (w7 h B i)
  unfold av
  rw [hz,zero_div]
end
section
open Matrix
open scoped ComplexConjugate
open BooleanPrograms
lemma OJ {lam nu:YoungDiagram}
    (h:Zaw lam nu) (B:ℕ) (hB:0 < B) (hn:nu.cells.card ≤ B)
    (hk:lam.cells.card < nu.cells.card):
    (nB B hB:Op (Bits (bA B)))*ᵥ
      ak (cd (al (diagramHookGrid B lam)) (al (diagramHookGrid B nu))
        (fun _=>false) (fun _=>false) (fun _=>false))=
    ∑ i:j0 lam nu B,(Zac (av lam nu B i.val):ℂ) •
      ak (cd (al (diagramHookGrid B lam))
        (al (diagramHookGrid B (cD nu (i.val.val,nu.rowLen i.val.val-1)
          (bj h i.val.val i.property)))) (fun _=>false)
        (au (aC B) i.val.val) (au (aC B) (nu.rowLen i.val.val-1))):=by
  let A:=ag (al (diagramHookGrid B lam)) (al (diagramHookGrid B nu))
  have hp:=An
    (a:=B*B+B*B) (b:=aC B) (c:=aC B) (d:=aC B)
    (lh B hB:Op (Bits (dU B))) A (fun _=>false) (fun _=>false) (fun _=>false)
    (fun i:Fin B=>(Zac (av lam nu B i):ℂ)) (fun _=>A) (aM B)
    (Nv h B hB hn hk)
  change ((ah (gh B):Op (Bits (bA B)))*
    aP (jP (B*B+B*B) (aC B) (aC B) (aC B))
      (lh B hB:Op (Bits (dU B))))*ᵥbasisColumn _=_
  dsimp only [A] at hp
  unfold cd
  rw [← Zap,hp,Zbs]
  simp only [Zba,de]
  let f:Fin B → Bits (bA B) → ℂ:=fun i=>
    (Zac (av lam nu B i):ℂ) •
      ak (gh B (cd (al (diagramHookGrid B lam))
        (al (diagramHookGrid B nu)) (aM B i) (fun _=>false) (fun _=>false)))
  let e:j0 lam nu B ↪ Fin B:=⟨Subtype.val,Subtype.val_injective⟩
  have he:(∑ i:j0 lam nu B,f (e i))=∑ i:Fin B,f i:=by
    apply yB
    intro i hi
    have hnot:¬lam.rowLen i.val < nu.rowLen i.val:=fun hh=>hi ⟨⟨i,hh⟩,rfl⟩
    dsimp only [f]
    rw [y1 h B i hnot,ZeZ,ZeI,zero_smul]
  change (∑ i:Fin B,f i)=_
  rw [← he]
  apply Zaj rfl
  intro i _
  dsimp only [f,e,Zas]
  rw [EE h B hn (al (diagramHookGrid B lam)) i.val i.property]
  rfl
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
lemma B9 (hF:∀ x,1 ≤ F x)
    (hn:NaturalPolynomialBound F n) (hq:NaturalPolynomialBound F q):
    NaturalPolynomialBound F (fun x=>ki (n x) (q x)):=by
  have hw:=wL hF hq
  unfold ki s8 qb
  with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
lemma Af (hF:∀ x,1 ≤ F x) (hn:NaturalPolynomialBound F n):
    NaturalPolynomialBound F (fun x=>bA (n x)):=by
  have hq:=hn.xE
  unfold bA aC qubits
  with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
lemma zY (hF:∀ x,1 ≤ F x) (hn:NaturalPolynomialBound F n):
    NaturalPolynomialBound F (fun x=>lU (n x)):=by
  have hq:NaturalPolynomialBound F (fun x=>aC (n x)):=by
    have hh:=hn.xE
    unfold aC qubits
    with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
  have hW:=Af hF hn
  have hc:=B9 hF hn hq
  unfold lU gx
  with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
lemma Bz (hF:∀ x,1 ≤ F x)
    (hn:NaturalPolynomialBound F n) (hr:NaturalPolynomialBound F r):
    NaturalPolynomialBound F (fun x=>lJ (n x) (r x)):=by
  have hW:=Af hF hn
  have hc:=zY hF hn
  have hcol:=Cz hF hn hr
  unfold lJ
  with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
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
lemma EH (hF:∀ x,1 ≤ F x)
    (hB:NaturalPolynomialBound F B) (hN:NaturalPolynomialBound F N):
    NaturalPolynomialBound F (fun x=>bq (B x) (N x)):=by
  have hq:=hB.xE
  unfold bq dq uU aC qubits
  with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
lemma Bm (hF:∀ x,1 ≤ F x)
    (hB:NaturalPolynomialBound F B) (hN:NaturalPolynomialBound F N) (hr:NaturalPolynomialBound F r):
    NaturalPolynomialBound F (fun x=>k6 (B x) (N x) (r x)):=by
  have hW:=EH hF hB hN
  have hp:NaturalPolynomialBound F (fun x=>r x+(bq (B x) (N x)+2)*N x):=by with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
  have hs:=Bz hF hB hp
  unfold k6
  with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
end
section
open Matrix
open scoped ComplexConjugate
open BooleanPrograms
lemma YZ {a b N:ℕ} (base:Fin N → Bits a) (history:Fin N → Bits b) (j:Fin N) (cell:Bits b):
    Zag (fun k=>ag (base k) (history k)) j (ag (base j) cell)=
      fun k=>ag (base k) (Zag history j cell k):=by
  funext k
  by_cases hk:k=j
  · subst k
    rw [ZaK,ZaK]
  · rw [Zax hk,Zax hk]
lemma Rn {B N:ℕ} {lam nu:YoungDiagram}
    (h:Zaw lam nu) (hB:0 < B) (hn:nu.cells.card ≤ B)
    (hk:lam.cells.card < nu.cells.card) (j:Fin N)
    (base:Fin N → Bits (B*B)) (history:Fin N → Bits (aC B+aC B))
    (hb:base j=al (diagramHookGrid B lam))
    (hh:history j=ag (fun _:Fin (aC B)=>false) (fun _:Fin (aC B)=>false)):
    (qS hB j:Op (Bits (bq B N)))*ᵥ
      ak (gK (al (diagramHookGrid B nu)) (fun _=>false) base history)=
      ∑ i:j0 lam nu B,(Zac (av lam nu B i.val):ℂ) •
        ak (gK
          (al (diagramHookGrid B (cD nu (i.val.val,nu.rowLen i.val.val-1)
            (bj h i.val.val i.property)))) (fun _=>false) base
          (Zag history j (ag (au (aC B) i.val.val)
            (au (aC B) (nu.rowLen i.val.val-1))))):=by
  let p:=mv B
  let A:=ag (al (diagramHookGrid B nu)) (fun _:Fin (aC B)=>false)
  let D:Fin N → Bits (uU B):=fun k=>ag (base k) (history k)
  let coeff:j0 lam nu B → ℂ:=fun i=>(Zac (av lam nu B i.val):ℂ)
  let A':j0 lam nu B → Bits (dq B):=fun i=>
    ag (al (diagramHookGrid B (cD nu (i.val.val,nu.rowLen i.val.val-1)
      (bj h i.val.val i.property)))) (fun _=>false)
  let cell:j0 lam nu B → Bits (aC B+aC B):=fun i=>
    ag (au (aC B) i.val.val) (au (aC B) (nu.rowLen i.val.val-1))
  let D':j0 lam nu B → Bits (uU B):=fun i=>ag (base j) (cell i)
  have aaO:(nB B hB:Op (Bits (bA B)))*ᵥ
      ak (fun k=>ag A (D j) (p k))=
      ∑ i:j0 lam nu B,coeff i • ak (fun k=>ag (A' i) (D' i) (p k)):=by
    dsimp only [A,D,A',D',cell,coeff,p]
    rw [hh,hb]
    simp only [Xr]
    exact OJ h B hB hn hk
  have hlift:=Cd p j
    (nB B hB:Op (Bits (bA B))) A D coeff A' D' aaO
  dsimp only [A,D,A',D',coeff] at hlift
  simp only [YZ] at hlift
  exact hlift
end
section
open Matrix
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases BooleanPrograms
lemma Nt (B N:ℕ) (hB:0 < B) (n:ℕ) (hn:n ≤ N):
    dd B N hB n hn=
      (ZbF (fun j:Fin n=>qS hB (Zaz hn j))).prod:=by
  induction n with
  | zero=>simp only [dd,Zfz,ZbN]
  | succ n ih=>
    rw [dd,ZfA,ZfB,Zdm,ZeF,
      ih (by omega)]
    rfl
lemma Ro (B N:ℕ) (hB:0 < B) (n:ℕ) (hn:n ≤ N) (hp:0 < n):
    dd B N hB n hn=
      dd B N hB (n-1) (by omega)*qS hB (⟨n-1,by omega⟩:Fin N):=by
  cases n with
  | zero=>omega
  | succ n=>rfl
lemma Rp (B N:ℕ) (hB:0 < B):
    dd B N hB N le_rfl=gd B N hB:=by
  rw [Nt]
  rfl
lemma PZ {B N:ℕ} {mu nu:YoungDiagram} (he:YoungEdge mu nu)
    (T:SYT mu) (hn:nu.cells.card ≤ N)
    (H:Fin N → Bits (aC B+aC B)):
    jE T.val (by have hc:=fK he;omega)
      (Zag H (⟨mu.cells.card,by have hc:=fK he;omega⟩:Fin N)
        (kI B (dG he)))=
      jE (ba he T).val hn H:=by
  funext j
  have hc:=fK he
  dsimp only [jE]
  by_cases hj:j.val < mu.cells.card
  · rw [dif_pos hj,dif_pos (by omega)]
    congr 1
    exact (sL he T ⟨j.val,hj⟩).symm
  · rw [dif_neg hj]
    by_cases hjlast:j.val=mu.cells.card
    · have hji:j=(⟨mu.cells.card,by omega⟩:Fin N):=Zak hjlast
      rw [hji,ZaK,dif_pos (by omega)]
      congr 1
      have hlast:=p4 he T
      convert hlast.symm using 1
      congr 1
    · rw [Zax (fun h=>hjlast (congrArg ZaV h)),dif_neg (by omega)]
end
section
set_option maxHeartbeats 800000
lemma IG (N B r:ℕ):
    i5 N B r=f3 (kj N B r):=rfl
lemma z_ {n m:ℕ} (i:Fin n) (j:Fin m):
    (finProdFinEquiv (i,j)).divNat=i:=congrArg ZaU ((finProdFinEquiv:Fin n×Fin m ≃ Fin (n*m)).symm_apply_apply (i,j))
lemma z9 {n m:ℕ} (i:Fin n) (j:Fin m):
    (finProdFinEquiv (i,j)).modNat=j:=congrArg Zbb ((finProdFinEquiv:Fin n×Fin m ≃ Fin (n*m)).symm_apply_apply (i,j))
lemma registerFiber_prefix_apply {a b:ℕ} (x:Bits a) (y:Bits b) (i:Fin a):
    ag x y (i.castAdd b)=x i:=congrFun (b4 x y) i
lemma wU {a b:ℕ} (x:Bits a) (y:Bits b) (i:Fin b):
    ag x y (i.natAdd a)=y i:=congrFun (b3 x y) i
lemma SI {N B r:ℕ} (color:Fin N → Bits r)
    (shared:Bits (dq B)) (base:Fin N → Bits (B*B))
    (history:Fin N → Bits (aC B+aC B)):
    ij color shared base history=
      gD (kj N B r)
        (fun k=>color (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
        (fG shared (fun j=>ag (base j) (history j))):=by
  apply (aI (Zaf (vV N B (aC B) r))).symm.injective
  funext w
  cases w with
  | inl p=>
    rcases p with ⟨j,k⟩
    refine Zao (fun k=>?_) (fun k=>?_) k
    · simp [ij,aI,eX,gD,kj,
        i4,oG,z_,z9,
        registerFiber_prefix_apply,wU,
        -ZcA]
    · simp [ij,aI,eX,gD,kj,
        i4,oG,z_,z9,
        registerFiber_prefix_apply,wU,
        -ZcA]
  | inr w=>cases w with
    | inl p=>
      rcases p with ⟨j,c⟩
      simp [ij,aI,eX,gD,kj,
        i4,oG,z_,z9,
        registerFiber_prefix_apply,wU,
        -ZcA]
    | inr s=>
      simp [ij,aI,eX,gD,kj,
        i4,oG,z_,z9,
        registerFiber_prefix_apply,wU,
        -ZcA]
end
section
open Matrix
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases BooleanPrograms
lemma OL (B N:ℕ) (hB:0 < B)
    (base:Fin N → Bits (B*B)) (history:Fin N → Bits (aC B+aC B)):
    (dd B N hB 0 (ZaE N):Op (Bits (bq B N)))*ᵥ
      ak (gK (al (diagramHookGrid B ⊥)) (fun _=>false) base history)=
      e_ HorizontalStripChain.empty (ZaE B) (ZaE N) base history:=by
  have adn (T:SYT (⊥:YoungDiagram)):
      jE T.val (ZaE N) history=history:=by
    funext j
    exact dif_neg (by simp only [ZdJ,Zeh];omega)
  have Tm:Zaa (SYT (⊥:YoungDiagram))=1:=Fintype.card_eq_one_iff.mpr
    ⟨vo ⊥,fun T=>emptyStandardTableau_subsingleton.elim T _⟩
  unfold e_
  simp_rw [adn]
  simp only [bB,one_smul,dd,Zgh,ZbW,
    Zci,ZbY,Tm,one_smul]
end
section
open Matrix
open scoped ComplexConjugate
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
lemma KD {mu kap nu:YoungDiagram} (he:mu=kap)
    (hmu:YoungEdge mu nu) (ad4:YoungEdge kap nu) (T:SYT mu):
    ba ad4 (tM he T)=ba hmu T:=by
  cases he
  rfl
lemma JX {lam nu:YoungDiagram} {B:ℕ}
    (h:Zaw lam nu) (hs:lam.cells.card < nu.cells.card)
    (hB:nu.cells.card ≤ B) (f:SYT lam → ℂ) (T:SYT nu)
    (hnz:(bV lam nu B hB*ᵥf) T≠0):
    ∃ p:StripRowTableau (B:=B) h,uK h p=T:=by
  have hpos:0 < nu.cells.card:=ZaE _ |>.trans_lt hs
  obtain ⟨mu,he,U,hmu,hU⟩:=rH nu (nu.cells.card-1) (by omega) T
  have hc:=fK he
  have ab2:lam.cells.card ≤ mu.cells.card:=by omega
  let r:Fin B:=⟨(dG he).1,(youngCell_row_lt_card nu _ (iA he).1).trans_le hB⟩
  have hr:lam.rowLen r.val < nu.rowLen r.val:=by
    by_contra hr
    have hz:=y1 h B r hr
    have hv:=stripPieriVector_append he B hB ab2 f U
    rw [hz,ZeZ,ZeI,zero_mul,hU] at hv
    exact hnz hv
  let i:j0 lam nu B:=⟨r,hr⟩
  have hshape:mu=n7 h i:=by
    apply ZcH
    rw [uA he]
    change nu.cells.erase (dG he)=nu.cells.erase (r.val,nu.rowLen r.val-1)
    exact congrArg (fun c=>nu.cells.erase c) (o_ nu _ (tG he))
  refine ⟨⟨i,tM hshape U⟩,?_⟩
  exact (KD hshape he (ly h i) U).trans hU
lemma KW {lam nu:YoungDiagram} {B:ℕ}
    (h:Zaw lam nu) (hs:lam.cells.card < nu.cells.card)
    (hB:nu.cells.card ≤ B) (f:SYT lam → ℂ) {Z:Type} [AddCommMonoid Z] [Module ℂ Z]
    (g:SYT nu → Z):
    (∑ T:SYT nu,(bV lam nu B hB*ᵥf) T • g T)=
      ∑ i:j0 lam nu B,∑ U:SYT (n7 h i),
        ((Zac (av lam nu B i.val):ℂ)*
          (bV lam (n7 h i) B
            (by have hc:=fK (ly h i);omega)*ᵥf) U) •
          g (ba (ly h i) U):=by
  have hpos:0 < nu.cells.card:=ZaE _ |>.trans_lt hs
  have hsum:=yB (tK (B:=B) h hpos)
    (fun T=>(bV lam nu B hB*ᵥf) T • g T) (by
      intro T hn
      by_cases hz:(bV lam nu B hB*ᵥf) T=0
      · rw [hz,zero_smul]
      · exact (hn (JX h hs hB f T hz)).elim)
  rw [←hsum,Zcz]
  apply Zaj rfl
  intro i _
  apply Zaj rfl
  intro U _
  dsimp only [tK,Zas,uK]
  have ab2:lam.cells.card ≤ (n7 h i).cells.card:=
    Zby (F_ h i.val.val i.property)
  rw [stripPieriVector_append (ly h i) B hB ab2]
  have aap:dG (ly h i)=(i.val.val,nu.rowLen i.val.val-1):=
    rK nu _ _
  have hr:(⟨(dG (ly h i)).1,
      (youngCell_row_lt_card nu _ (iA (ly h i)).1).trans_le hB⟩:Fin B)=i.val:=
    Zak (congrArg ZaU aap)
  rw [hr]
end
section
open Matrix
open GTAlternating.Bases
lemma stripChainPeel_remaining {lam mu nu:YoungDiagram} (p:aT lam)
    (h:Zaw lam nu) (hs:lam.cells.card < nu.cells.card)
    (q:aT mu) (hp:u9 (.snoc p h hs) q)
    (B:ℕ) (hB:mu.cells.card ≤ B) (hlB:lam.cells.card ≤ B):
    bB q B hB=bV lam mu B hB*ᵥstripChainVector p B hlB:=by
  cases hp with
  | shorten p hnu ab1 hmu ab2=>rfl
  | finish p h hs=>rw [KY,ZbW]
end
section
set_option maxHeartbeats 800000
open Matrix
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases BooleanPrograms
lemma P3 {B N:ℕ} (hB:0 < B) {lam nu:YoungDiagram}
    (p:aT lam) (h:Zaw lam nu)
    (hs:lam.cells.card < nu.cells.card) (hb:nu.cells.card ≤ B) (hn:nu.cells.card ≤ N)
    (base:Fin N → Bits (B*B))
    (ih:∀ (mu:YoungDiagram) (q:aT mu),mu.cells.card < nu.cells.card →
      ∀ (abe:mu.cells.card ≤ B) (hmuN:mu.cells.card ≤ N)
        (H:Fin N → Bits (aC B+aC B)),
        (∀ t:Fin mu.cells.card,base (Zaz hmuN t)=al (diagramHookGrid B (bW q t))) →
        (∀ t:Fin mu.cells.card,H (Zaz hmuN t)=hO B) →
        (dd B N hB mu.cells.card hmuN:Op (Bits (bq B N)))*ᵥ
          ak (gK (al (diagramHookGrid B mu)) (fun _=>false) base H)=
          e_ q abe hmuN base H)
    (history:Fin N → Bits (aC B+aC B))
    (hbase:∀ t:Fin nu.cells.card,base (Zaz hn t)=
      al (diagramHookGrid B (bW (.snoc p h hs) t)))
    (hzero:∀ t:Fin nu.cells.card,history (Zaz hn t)=hO B):
    (dd B N hB nu.cells.card hn:Op (Bits (bq B N)))*ᵥ
      ak (gK (al (diagramHookGrid B nu)) (fun _=>false) base history)=
      e_ (.snoc p h hs) hb hn base history:=by
  have hpos:0 < nu.cells.card:=ZaE _ |>.trans_lt hs
  let j:Fin N:=⟨nu.cells.card-1,by omega⟩
  have hbj:base j=al (diagramHookGrid B lam):=by
    have hh:=hbase ⟨nu.cells.card-1,by omega⟩
    exact hh.trans (congrArg (fun D=>al (diagramHookGrid B D)) (Xt p h hs hpos))
  have hhj:history j=hO B:=hzero ⟨nu.cells.card-1,by omega⟩
  have hstep:=Rn h hB hb hs j base history hbj hhj
  rw [Ro B N hB nu.cells.card hn hpos]
  change ((dd B N hB (nu.cells.card-1) _:Op (Bits (bq B N)))*
    (qS hB j:Op (Bits (bq B N))))*ᵥbasisColumn _=_
  rw [←Zap,hstep,Zbs]
  simp only [Zba]
  unfold e_
  dsimp only [bB]
  rw [KW h hs hb]
  apply Zaj rfl
  intro i _
  let mu:=n7 h i
  let he:=ly h i
  have hc:=fK he
  change nu.cells.card=mu.cells.card+1 at hc
  have abe:mu.cells.card ≤ B:=by omega
  have hmuN:mu.cells.card ≤ N:=by omega
  have ac6:mu.cells.card < nu.cells.card:=by omega
  have ac7:nu.cells.card-1=mu.cells.card:=by omega
  obtain ⟨q,hq⟩:=VR p h hs (Pg h i.val.val i.property)
  change aT mu at q
  let H:Fin N → Bits (aC B+aC B):=
    Zag history j (kI B (i.val.val,nu.rowLen i.val.val-1))
  have aaL:∀ t:Fin mu.cells.card,base (Zaz hmuN t)=
      al (diagramHookGrid B (bW q t)):=by
    intro t
    have hbt:=hbase (Zaz (by omega:mu.cells.card ≤ nu.cells.card) t)
    have hpt:=Xs hq he t
    exact hbt.trans (congrArg (fun D=>al (diagramHookGrid B D)) hpt.symm)
  have aaJ:∀ t:Fin mu.cells.card,H (Zaz hmuN t)=hO B:=by
    intro t
    have hne:Zaz hmuN t≠j:=by
      intro hh
      have ht:=t.isLt
      have hv:=congrArg ZaV hh
      dsimp only [j] at hv
      simp only [Zdb] at hv
      omega
    dsimp only [H]
    rw [Zax hne]
    exact hzero (Zaz (by omega:mu.cells.card ≤ nu.cells.card) t)
  have hip:=ih mu q ac6 abe hmuN H aaL aaJ
  have aap:dG he=(i.val.val,nu.rowLen i.val.val-1):=rK nu _ _
  have aa4 (U:SYT mu):jE U.val hmuN H=
      jE (ba he U).val hn history:=by
    have hj:j=(⟨mu.cells.card,by omega⟩:Fin N):=Zak ac7
    dsimp only [H]
    rw [hj,←aap]
    exact PZ he U hn history
  have hrem:bB q B abe=bV lam mu B abe*ᵥstripChainVector p B (hs.le.trans hb):=
    stripChainPeel_remaining p h hs q hq B abe (hs.le.trans hb)
  have hprefix:dd B N hB (nu.cells.card-1) (by omega)=
      dd B N hB mu.cells.card hmuN:=by congr 1
  rw [hprefix]
  change (Zac (av lam nu B i.val):ℂ) •
    ((dd B N hB mu.cells.card hmuN:Op (Bits (bq B N)))*ᵥ
      ak (gK (al (diagramHookGrid B mu)) (fun _=>false) base H))=_
  rw [hip]
  unfold e_
  simp only [ZcJ,smul_smul]
  apply Zaj rfl
  intro U _
  rw [congrFun hrem U,aa4]
end
section
set_option maxHeartbeats 800000
open Matrix
open GTAlternating.Bases BooleanPrograms
lemma VS {B N:ℕ} (hB:0 < B) {nu:YoungDiagram}
    (p:aT nu) (hb:nu.cells.card ≤ B) (hn:nu.cells.card ≤ N)
    (base:Fin N → Bits (B*B))
    (history:Fin N → Bits (aC B+aC B))
    (hbase:∀ t:Fin nu.cells.card,base (Zaz hn t)=
      al (diagramHookGrid B (bW p t)))
    (hzero:∀ t:Fin nu.cells.card,history (Zaz hn t)=hO B):
    (dd B N hB nu.cells.card hn:Op (Bits (bq B N)))*ᵥ
      ak (gK (al (diagramHookGrid B nu)) (fun _=>false) base history)=
      e_ p hb hn base history:=by
  have main:∀ s:ℕ,∀ (nu:YoungDiagram) (p:aT nu),nu.cells.card=s →
      ∀ (hb:nu.cells.card ≤ B) (hn:nu.cells.card ≤ N)
        (history:Fin N → Bits (aC B+aC B)),
        (∀ t:Fin nu.cells.card,base (Zaz hn t)=
          al (diagramHookGrid B (bW p t))) →
        (∀ t:Fin nu.cells.card,history (Zaz hn t)=hO B) →
        (dd B N hB nu.cells.card hn:Op (Bits (bq B N)))*ᵥ
          ak (gK (al (diagramHookGrid B nu)) (fun _=>false) base history)=
          e_ p hb hn base history:=by
    intro s
    induction s using Zfu with
    | h s ih=>
      intro nu p Tm hb hn history hbase hzero
      cases p with
      | empty=>exact OL B N hB base history
      | @snoc lam nu p h hs=>
        apply P3 hB p h hs hb hn base _ history hbase hzero
        intro mu q hsmall abe hmuN H aaL aaJ
        exact ih mu.cells.card (hsmall.trans_eq Tm) mu q rfl abe hmuN H aaL aaJ
  exact main nu.cells.card nu p rfl hb hn history hbase hzero
lemma P4 {B N:ℕ} (hB:0 < B) {nu:YoungDiagram}
    (p:aT nu) (hb:nu.cells.card ≤ B) (hn:nu.cells.card=N)
    (base:Fin N → Bits (B*B))
    (hbase:∀ t:Fin nu.cells.card,base (ZaI hn t)=al (diagramHookGrid B (bW p t))):
    (gd B N hB:Op (Bits (bq B N)))*ᵥ
      ak (gK (al (diagramHookGrid B nu)) (fun _=>false) base (fun _=>hO B))=
      e_ p hb hn.le base (fun _=>hO B):=by
  have h:=VS hB p hb hn.le base (fun _=>hO B) hbase (fun _=>rfl)
  have hp:dd B N hB nu.cells.card hn.le=gd B N hB:=by
    subst N
    exact Rp B _ hB
  rw [hp] at h
  exact h
end
section
open Matrix
open GTAlternating.Bases BooleanPrograms
lemma Yt {nu:YoungDiagram} (p:aT nu) (B:ℕ)
    (hB:0 < B) (hb:nu.cells.card ≤ B) {r:ℕ} (color:Fin nu.cells.card → Bits r):
    (c6 (i5 nu.cells.card B r) (gd B nu.cells.card hB):
      Op (Bits (pv nu.cells.card B (aC B) r)))*ᵥ
      ak (ij color
        (ag (al (diagramHookGrid B nu)) (fun _=>false))
        (fun j=>al (diagramHookGrid B (bW p j))) (fun _=>hO B))=
      ∑ T:SYT nu,bB p B hb T • ak (ij color
        (ag (al (diagramHookGrid B ⊥)) (fun _=>false))
        (fun j=>al (diagramHookGrid B (bW p j)))
        (fun j=>kI B (T.val.val j))):=by
  let base:Fin nu.cells.card → Bits (B*B):=fun j=>al (diagramHookGrid B (bW p j))
  let H:Fin nu.cells.card → Bits (aC B+aC B):=fun _=>hO B
  let x:Bits (nu.cells.card*r):=fun k=>color (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  have hp:=P4 hB p hb rfl base (fun _=>rfl)
  unfold e_ at hp
  have hl:=lifted_sumFrame_preparation (kj nu.cells.card B r) x
    (gd B nu.cells.card hB:Op (Bits (bq B nu.cells.card)))
    (gK (al (diagramHookGrid B nu)) (fun _=>false) base H)
    (bB p B hb)
    (fun T:SYT nu=>gK (al (diagramHookGrid B ⊥)) (fun _=>false) base
      (jE T.val le_rfl H)) hp
  rw [←IG] at hl
  have hh (T:SYT nu):jE T.val le_rfl H=fun j=>kI B (T.val.val j):=by
    funext j
    exact dif_pos j.isLt
  simp_rw [hh] at hl
  change aP (i5 nu.cells.card B r)
    (gd B nu.cells.card hB:Op (Bits (bq B nu.cells.card)))*ᵥbasisColumn _=_
  simp_rw [SI]
  exact hl
end
section
lemma XP {I J K:Type} (f:(I → Bool) → J → Bool)
    (control:I → Bool) (rest:K → Bool):
    q5 f (eX control (fun _=>false) rest)=eX control (f control) rest:=by
  funext w
  cases w with
  | inl i=>rfl
  | inr w=>cases w with
    | inl j=>change ZaG false (f control j)=f control j;cases f control j <;> rfl
    | inr k=>rfl
lemma Iq {I J K:Type} [Fintype I] [Fintype J] [Fintype K]
    (f:(I → Bool) → J → Bool) (control:I → Bool) (rest:K → Bool):
    qe (K:=K) f
      (aI (Zaf _) (eX control (fun _=>false) rest))=
      aI (Zaf _) (eX control (f control) rest):=by
  rw [zW,XP]
end
section
open Matrix
open BooleanPrograms
lemma M1 {I J K:Type} [Fintype I] [Fintype J] [Fintype K]
    (g:(J → Bool) → I → Bool) (y:J → Bool) (rest:K → Bool):
    q6 (K:=K) g (aI (Zaf _) (eX (g y) y rest))=
      aI (Zaf _) (eX (fun _=> false) y rest):=by
  rw [q6,d5]
  apply congrArg (aI (Zaf _))
  funext w
  have hread:(fun j=> eX (g y) y rest (vL (I:=I) (J:=J) (K:=K) j))=
      (fun j=> y ((Zaf J).symm j)):=rfl
  simp only [eO,hread]
  rcases w with i|(j|k) <;>
    simp [vw,eX,iZ]
end
section
open Matrix
open BooleanPrograms
lemma Pn {I J K:Type} [Fintype I] [Fintype J] [Fintype K]
    (f:(I → Bool) → J → Bool) (g:(J → Bool) → I → Bool)
    (x:I → Bool) (hx:g (f x)=x) (rest:K → Bool):
    pV (K:=K) f g
      (aI (Zaf _) (eX x (fun _=> false) rest))=
      aI (Zaf _) (eX (fun _=> false) (f x) rest):=by
  rw [pV,Zbi,Iq]
  simpa only [hx] using M1 g (f x) rest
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
lemma JO {n q:ℕ} (hq:n ≤ 2^q) (T:YoungTableau n):
    nQ n q (s5 q T)=sO q T:=by
  have H:=Pn (K:=PEmpty) (ld q) (ni q)
    (bb q T) (L6 hq T) (fun i:PEmpty=> nomatch i)
  simp only [Bh hq T] at H
  convert H using 1 <;> rfl
lemma tableauFourierHistory_card_bound (n:ℕ):Zaa (dB n) ≤ 2*(n*(n*n)):=by
  have H:=Lw n
  simp only [dB,vW,Zck,Zef,Zan]
  omega
lemma tableauFormatWidth_bound (n q:ℕ):lx n q ≤ n*(q+q)+2*(n*(n*n)):=by
  have H:=tableauFourierHistory_card_bound n
  simp only [dB,Zck] at H
  simp only [lx,rG,dR,Zck,Zan,Fintype.card_pempty,ZbG]
  omega
lemma Fr:
    NaturalPolynomialBound (fun x:ℕ×ℕ=> x.1+x.2+2) (fun x=> nR x.1 x.2):=by
  let F:ℕ×ℕ → ℕ:=fun x=> x.1+x.2+2
  have hF:∀ x,1 ≤ F x:=by intro x;dsimp [F];omega
  have hn:NaturalPolynomialBound F (fun x=> x.1):=(NaturalPolynomialBound.base F).mono (by intro x;dsimp [F];omega)
  have hq:NaturalPolynomialBound F (fun x=> x.2):=(NaturalPolynomialBound.base F).mono (by intro x;dsimp [F];omega)
  have hh:NaturalPolynomialBound F (fun x=> Zaa (dB x.1)):=
    (show NaturalPolynomialBound F (fun x=> 2*(x.1*(x.1*x.1))) from by with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _).mono (fun x=> tableauFourierHistory_card_bound x.1)
  have hw:NaturalPolynomialBound F (fun x=> lx x.1 x.2):=
    (show NaturalPolynomialBound F (fun x=> x.1*(x.2+x.2)+2*(x.1*(x.1*x.1))) from by with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _).mono (fun x=> tableauFormatWidth_bound x.1 x.2)
  unfold nR
  with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
end
section
open BooleanPrograms
lemma xm {n r:ℕ} (beta:Bits (n*r)) (Q:Bits (n*((qubits n+1)+(qubits n+1))))
    (F:dB n → Bool) (shared:Bits (dq n))
    (base:Fin n → Bits (n*n)) (H:Fin n → Bits ((qubits n+1)+(qubits n+1))) (w:cU n r):
    d3 beta Q F shared base H (Zaf _ w)=cF beta Q F shared base H w:=by
  simp only [d3,aI,ZaQ,Zah]
lemma EP {n r:ℕ} (w:sU n n r):
    jq n r (Zaf _ (i4 n n r w))=
      Zaf _ (vD w):=by
  simp only [jq,Zbz,ZbB,
    Zas,Zah]
lemma Rq {N B r:ℕ} (color:Fin N → Bits r)
    (shared:Bits (dq B)) (base:Fin N → Bits (B*B))
    (history:Fin N → Bits (aC B+aC B)) (w:sU N B r):
    ij color shared base history (Zaf _ (i4 N B r w))=
      Zbd (fun p:Fin N×Fin r=> color p.1 p.2)
        (Zbd shared (Zbd (fun p=> base p.1 p.2) (fun p=> history p.1 p.2))) w:=by
  rcases w with p|(p|(p|p))
  all_goals simp only [ij,aI,ZaQ,Zah,
    i4,eX,Zbt,ZaP,ZaS,ZaT]
  · rw [Zbu]
lemma CF {n r:ℕ} (beta:Bits (n*r))
    (Q:Bits (n*((qubits n+1)+(qubits n+1)))) (F:dB n → Bool)
    (shared:Bits (dq n)) (base:Fin n → Bits (n*n))
    (H:Fin n → Bits ((qubits n+1)+(qubits n+1))):
    (fun i=> d3 beta Q F shared base H (jq n r i))=
      ij (fun j k=> beta (finProdFinEquiv (j,k))) shared base H:=by
  funext i
  obtain ⟨w,rfl⟩:=((i4 n n r).trans (Zaf _)).surjective i
  simp only [Zbi]
  rw [EP,xm,Rq]
  rcases w with p|(p|(p|p)) <;> rfl
lemma K3 {n r:ℕ} (beta:Bits (n*r))
    (Q:Bits (n*((qubits n+1)+(qubits n+1)))) (F:dB n → Bool)
    (shared abi:Bits (dq n)) (base base':Fin n → Bits (n*n))
    (H H':Fin n → Bits ((qubits n+1)+(qubits n+1))):
    (fun j:aS (jq n r)=> d3 beta Q F shared base H j.val)=
      (fun j:aS (jq n r)=> d3 beta Q F abi base' H' j.val):=by
  funext j
  obtain ⟨w,hw⟩:=(Zaf (cU n r)).surjective j.val
  have hnot:∀ v:sU n n r,vD v≠w:=by
    intro v hv
    have H:=EP v
    rw [hv,hw] at H
    exact j.property _ H
  rw [← hw,xm,xm]
  cases w with
  | inl w=>
    rcases w with i|(i|(i|(i|(v|i))))
    · rfl
    · rfl
    · rfl
    · rfl
    · rcases v with p|(p|(p|(p|p))) <;> rfl
    · rfl
  | inr w=>
    rcases w with i|(i|i)
    · exact (hnot (.inr (.inl i)) rfl).elim
    · exact (hnot (.inr (.inr (.inl i))) rfl).elim
    · exact (hnot (.inr (.inr (.inr i))) rfl).elim
end
section
namespace HookContent
lemma Rb:
    NaturalPolynomialBound (fun x:ℕ×ℕ=>x.1+x.2+2) (fun x=>v9 x.1 x.2):=by
  have hbase:∀ x:ℕ×ℕ,1≤x.1+x.2+2:=fun x=>by omega
  have hfirst:NaturalPolynomialBound (fun x:ℕ×ℕ=>x.1+x.2+2) ZaU:=
    (NaturalPolynomialBound.base _).mono (fun x=>by omega)
  have hsecond:NaturalPolynomialBound (fun x:ℕ×ℕ=>x.1+x.2+2) Zbb:=
    (NaturalPolynomialBound.base _).mono (fun x=>by omega)
  have htable:=PO
  unfold v9
  with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
end HookContent
end
section
namespace HookContent
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma Yx {nu:YoungDiagram} {b B q:ℕ} (hB:nu.cells.card ≤ B)
    (hb:nu.colLen 0 ≤ b) (hfit:b+B < 2^q) (x:lG B b):
    wj (wu q (diagramHookGrid B nu) x)=na (B:=B) q (ot hB hb x):=by
  funext j
  cases j with
  | inl c=> rfl
  | inr j=>
    cases j with
    | inr c=> rfl
    | inl p=>
      obtain ⟨c,j⟩:=p
      change (if diagramHookGrid B nu c then WordOp.wordValue .add (au q (x c).val)
        (au q (mj c)) else au q B) j=_
      by_cases hc:(c.1.val,c.2.val) ∈ nu.cells
      · have hg:diagramHookGrid B nu c=true:=decide_eq_true hc
        rw [if_pos hg]
        have hr:=content_row_lt hb (⟨(c.1.val,c.2.val),hc⟩:nu.cells)
        change c.1.val < b at hr
        have hv:=(x c).isLt
        change (x c).val < max 1 (b+c.2.val-c.1.val) at hv
        have hcol:=c.2.isLt
        have hbase:mj c < 2^q:=by unfold mj;omega
        have hx:(x c).val < 2^q:=by omega
        have htotal:(x c).val+mj c < 2^q:=by unfold mj;omega
        have hval:=WordOp.xj .add (au q (x c).val)
          (au q (mj c)) trivial
        rw [bL hx,bL hbase] at hval
        change af (WordOp.wordValue .add _ _)=((x c).val+mj c)%2^q at hval
        rw [Zbj htotal] at hval
        rw [← k1 (WordOp.wordValue .add (au q (x c).val)
          (au q (mj c))) j,hval]
        congr 1
        change (x c).val+mj c=cH (extendContent (ot hB hb x)) c
        unfold cH extendContent
        rw [dif_pos hc]
        change (x c).val+mj c=(1+(c.1.val:ℤ)-(c.2.val:ℤ)+
          ((x (diagramCellGrid hB ⟨(c.1.val,c.2.val),hc⟩)).val:ℤ)+(B:ℤ)).toNat
        have he:diagramCellGrid hB ⟨(c.1.val,c.2.val),hc⟩=c:=ZaA (Zak rfl) (Zak rfl)
        rw [he]
        unfold mj
        omega
      · have hg:diagramHookGrid B nu c=false:=decide_eq_false hc
        rw [if_neg (by rw [hg];decide)]
        change au q B j=au q (cH (extendContent (ot hB hb x)) c) j
        unfold cH extendContent
        rw [dif_neg hc]
        simp only [zero_add,Int.toNat_natCast]
end HookContent
end
section
namespace HookContent
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma YC {B q:ℕ} (x:c9 B q → Bool) (c d:HookGrid B):
    o7 x c d ↔ x (.inl d)=true ∧
      (kJ x d < kJ x c ∨
        kJ x d=kJ x c ∧ cellCode d < cellCode c):=by
  unfold o7
  apply and_congr_right
  intro hg
  split_ifs <;> omega
end HookContent
end
section
namespace HookContent
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma IJ:
    NaturalPolynomialBound (fun x:ℕ×ℕ=> x.1+x.2+2) (fun x=> pc x.1 x.2):=by
  have hbase:∀ x:ℕ×ℕ,1 ≤ x.1+x.2+2:=fun x=> by omega
  have hB:NaturalPolynomialBound (fun x:ℕ×ℕ=> x.1+x.2+2) ZaU:=
    (NaturalPolynomialBound.base _).mono (fun x=> by omega)
  have hq:NaturalPolynomialBound (fun x:ℕ×ℕ=> x.1+x.2+2) Zbb:=
    (NaturalPolynomialBound.base _).mono (fun x=> by omega)
  unfold pc uY
  with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
end HookContent
end
section
namespace HookContent
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma KQ:
    NaturalPolynomialBound (fun x:ℕ×ℕ=> x.1+x.2+2) (fun x=> qg x.1 x.2):=by
  have hbase:∀ x:ℕ×ℕ,1 ≤ x.1+x.2+2:=fun x=> by omega
  have hB:NaturalPolynomialBound (fun x:ℕ×ℕ=> x.1+x.2+2) ZaU:=
    (NaturalPolynomialBound.base _).mono (fun x=> by omega)
  have hq:NaturalPolynomialBound (fun x:ℕ×ℕ=> x.1+x.2+2) Zbb:=
    (NaturalPolynomialBound.base _).mono (fun x=> by omega)
  have hsort:=IJ
  unfold qg
  with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
end HookContent
end
section
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
end
section
namespace HookContent
open BooleanPrograms
lemma EA {nu:YoungDiagram} {b B q:ℕ} (hB:nu.cells.card ≤ B)
    (T:BoundedSemistandard nu b) (c:nu.cells):
    (fun j=> oV (B:=B) q T (diagramCellGrid hB c,j))=
      au q (boundedSemistandardCells T c).val:=by
  funext j
  change (if h:(c.val.1,c.val.2) ∈ nu.cells then
    Zay (boundedSemistandardCells T ⟨(c.val.1,c.val.2),h⟩).val j.val else false)=_
  rw [dif_pos c.property]
  have he:(⟨(c.val.1,c.val.2),c.property⟩:nu.cells)=c:=by apply ZaC;rfl
  rw [he]
  rfl
lemma tableauGridCode_cell_value {nu:YoungDiagram} {b B q:ℕ} (hB:nu.cells.card ≤ B)
    (hfit:b ≤ 2^q) (T:BoundedSemistandard nu b) (c:nu.cells):
    af (fun j=> oV (B:=B) q T (diagramCellGrid hB c,j))=
      (boundedSemistandardCells T c).val:=by
  rw [EA hB T c]
  exact bL ((boundedSemistandardCells T c).isLt.trans_le hfit)
end HookContent
end
section
namespace HookContent
open BooleanPrograms
lemma yX {nu:YoungDiagram} {b B q:ℕ} (hB:nu.cells.card ≤ B)
    (hfit:b ≤ 2^q) (T:BoundedSemistandard nu b) (c:nu.cells):
    kJ (cm (B:=B) q T) (diagramCellGrid hB c)=
      (boundedSemistandardCells T c).val:=
  tableauGridCode_cell_value hB hfit T c
lemma Li {nu:YoungDiagram} {b B q:ℕ} (hB:nu.cells.card ≤ B)
    (hfit:b ≤ 2^q) (T:BoundedSemistandard nu b) (c d:nu.cells):
    o7 (cm (B:=B) q T) (diagramCellGrid hB c) (diagramCellGrid hB d) ↔
      sG (cJ hB) (boundedSemistandardCells T) d <
        sG (cJ hB) (boundedSemistandardCells T) c:=by
  rw [YC,yX hB hfit T c,yX hB hfit T d]
  have hg:cm (B:=B) q T (.inl (diagramCellGrid hB d))=true:=decide_eq_true d.property
  rw [hg]
  have he:=(stableLetterKey_lt_iff (cJ hB) (boundedSemistandardCells T) d c).symm
  change ((boundedSemistandardCells T d).val < (boundedSemistandardCells T c).val ∨
    (boundedSemistandardCells T d).val=(boundedSemistandardCells T c).val ∧
      cellCode (diagramCellGrid hB d) < cellCode (diagramCellGrid hB c)) ↔ _ at he
  simpa using he
lemma Qi {nu:YoungDiagram} {b B q:ℕ} (hB:nu.cells.card ≤ B)
    (hfit:b ≤ 2^q) (T:BoundedSemistandard nu b) (c:nu.cells):
    g8 (uX (cm (B:=B) q T) (diagramCellGrid hB c))=
      (oj (cJ hB) (boundedSemistandardCells T) c).val:=by
  have he:(Finset.univ.filter (fun d:nu.cells=>
      sG (cJ hB) (boundedSemistandardCells T) d <
      sG (cJ hB) (boundedSemistandardCells T) c)).card=
      (Finset.univ.filter (fun j:Fin (B*B)=>
        uX (cm (B:=B) q T) (diagramCellGrid hB c) j=true)).card:=by
    apply Zfj (fun d _=> cJ hB d)
    · intro d hd
      apply Finset.mem_filter.mpr
      refine ⟨Zat _,?_⟩
      change fc (o7 _ _ (codeCell (cJ hB d)))=true
      rw [eC]
      have hg:codeCell (cJ hB d)=diagramCellGrid hB d:=codeCell_cellCode _
      rw [hg,Li hB hfit T c d]
      exact (Finset.mem_filter.mp hd).2
    · intro d hd e he hde
      exact (cJ hB).injective hde
    · intro j hj
      have hm:=(Finset.mem_filter.mp hj).2
      change fc (o7 _ _ (codeCell j))=true at hm
      rw [eC] at hm
      have hg:diagramHookGrid B nu (codeCell j)=true:=hm.1
      have hmem:((codeCell j).1.val,(codeCell j).2.val) ∈ nu.cells:=of_decide_eq_true hg
      let d:nu.cells:=⟨((codeCell j).1.val,(codeCell j).2.val),hmem⟩
      have abf:diagramCellGrid hB d=codeCell j:=ZaA (Zak rfl) (Zak rfl)
      refine ⟨d,Finset.mem_filter.mpr ⟨Zat _,?_⟩,?_⟩
      · apply (Li hB hfit T c d).mp
        rw [abf]
        exact hm
      · apply Zak
        change cellCode (diagramCellGrid hB d)=j.val
        rw [abf,YQ]
  rw [rz,← he,stableLetterRank_count]
lemma F7 {nu:YoungDiagram} {b B q:ℕ} (hB:nu.cells.card ≤ B)
    (hfit:b ≤ 2^q) (T:BoundedSemistandard nu b) (c:nu.cells) (j:Fin (B*B+1)):
    mW (cm (B:=B) q T) (diagramCellGrid hB c) j=true ↔
      (oj (cJ hB) (boundedSemistandardCells T) c).val=j.val:=by
  simp only [mW,pF,decide_eq_true_eq,Qi hB hfit T c]
end HookContent
end
section
namespace HookContent
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma X7 {nu:YoungDiagram} {b B q:ℕ} (hB:nu.cells.card ≤ B)
    (hfit:b ≤ 2^q) (T:BoundedSemistandard nu b) (d:HookGrid B) (j:Fin (B*B+1)):
    cm (B:=B) q T (.inl d)*mW (cm (B:=B) q T) d j=true ↔
      ∃ c:nu.cells,diagramCellGrid hB c=d ∧
        (oj (cJ hB) (boundedSemistandardCells T) c).val=j.val:=by
  rw [bool_mul_eq_true]
  constructor
  · intro h
    have hm:(d.1.val,d.2.val) ∈ nu.cells:=of_decide_eq_true h.1
    let c:nu.cells:=⟨(d.1.val,d.2.val),hm⟩
    have hc:diagramCellGrid hB c=d:=ZaA (Zak rfl) (Zak rfl)
    refine ⟨c,hc,?_⟩
    exact (F7 hB hfit T c j).mp (hc ▸ h.2)
  · rintro ⟨c,rfl,hc⟩
    exact ⟨decide_eq_true c.property,(F7 hB hfit T c j).mpr hc⟩
lemma EY {nu:YoungDiagram} {b B q:ℕ} (hB:nu.cells.card ≤ B)
    (hfit:b ≤ 2^q) (T:BoundedSemistandard nu b) (c:nu.cells) (d:HookGrid B)
    (j:Fin (B*B+1)) (hj:j.val=(oj (cJ hB) (boundedSemistandardCells T) c).val):
    cm (B:=B) q T (.inl d)*mW (cm (B:=B) q T) d j=true ↔
      d=diagramCellGrid hB c:=by
  rw [X7 hB hfit T d j]
  constructor
  · rintro ⟨e,he,hr⟩
    have hec:e=c:=stableLetterRank_injective _ _ (Zak (hr.trans hj))
    subst e
    exact he.symm
  · intro hd
    exact ⟨c,hd.symm,hj.symm⟩
lemma Rr {nu:YoungDiagram} {b B q:ℕ} (hB:nu.cells.card ≤ B)
    (hfit:b ≤ 2^q) (T:BoundedSemistandard nu b) (c:nu.cells) (j:Fin (B*B))
    (hj:j.val=(oj (cJ hB) (boundedSemistandardCells T) c).val):
    iM (cm (B:=B) q T) j=au q (boundedSemistandardCells T c).val:=by
  funext k
  unfold iM
  rw [Zbw (diagramCellGrid hB c)]
  · have hc:=(EY hB hfit T c (diagramCellGrid hB c) j.castSucc hj).mpr rfl
    change _*_=_
    rw [hc]
    change oV (B:=B) q T (diagramCellGrid hB c,k)=_
    exact congrFun (EA hB T c) k
  · intro d hd hne
    have hzero:cm (B:=B) q T (.inl d)*mW (cm (B:=B) q T) d j.castSucc=0:=by
      apply Bool.eq_false_iff.mpr
      intro h
      exact hne ((EY hB hfit T c d j.castSucc hj).mp h)
    rw [hzero,zero_mul]
  · simp
lemma TW {nu:YoungDiagram} {b B q:ℕ} (hB:nu.cells.card ≤ B)
    (hfit:b ≤ 2^q) (T:BoundedSemistandard nu b) (j:Fin (B*B)) (hj:j.val < nu.cells.card):
    iM (cm (B:=B) q T) j=au q
      (r5 (cJ hB) (boundedSemistandardCells T) ⟨j.val,by simpa only [ZdI] using hj⟩).val:=by
  let e:=uE (cJ hB) (boundedSemistandardCells T)
  let c:=e.symm ⟨j.val,by simpa only [ZdI] using hj⟩
  have hc:j.val=(oj (cJ hB) (boundedSemistandardCells T) c).val:=
    (congrArg ZaV (e.apply_symm_apply ⟨j.val,by simpa only [ZdI] using hj⟩)).symm
  exact Rr hB hfit T c j hc
end HookContent
end
section
namespace HookContent
open BooleanPrograms
lemma No {nu:YoungDiagram} {b B q:ℕ} (hB:nu.cells.card ≤ B)
    (hfit:b ≤ 2^q) (T:BoundedSemistandard nu b) (c:nu.cells) (j:Fin (B*B)):
    sD (cm (B:=B) q T) (.inr (j,diagramCellGrid hB c))=true ↔
      (boundedSemistandardCells T c).val <
        af (iM (cm (B:=B) q T) j):=by
  change fc (ra _ _)=true ↔ _
  rw [eC]
  have hg:cm (B:=B) q T (.inl (diagramCellGrid hB c))=true:=decide_eq_true c.property
  change cm (B:=B) q T (.inl (diagramCellGrid hB c))=true ∧
    kJ (cm (B:=B) q T) (diagramCellGrid hB c) <
      af (iM (cm (B:=B) q T) j) ↔ _
  rw [hg,yX hB hfit T c]
  simp
end HookContent
end
section
lemma ID {lam nu:YoungDiagram} (p:aT lam)
    (h:Zaw lam nu) (hs:lam.cells.card < nu.cells.card) (f:ℕ → ℕ):
    (∑ i:Fin nu.cells.card,f (aG (.snoc p h hs) i))=
      (∑ i:Fin lam.cells.card,f (aG p i))+
        (nu.cells.card-lam.cells.card)*f (a5 p).length:=by
  have H:=congrArg (fun l:List ℕ=> (l.map f).sum) (Hp p h hs)
  simpa only [Zet,List.map_append,List.map_replicate,List.sum_append,List.sum_replicate,
    List.sum_ofFn,Zbe,nsmul_eq_mul,Nat.cast_id] using H
lemma P2 {lam nu:YoungDiagram} (p:aT lam)
    (h:Zaw lam nu) (hs:lam.cells.card < nu.cells.card) (f:ℕ → ℕ):
    (∑ c:nu.cells,f (ez (.snoc p h hs) c.val.1 c.val.2))=
      (∑ c:lam.cells,f (ez p c.val.1 c.val.2))+
        (nu.cells.card-lam.cells.card)*f (a5 p).length:=by
  rw [Finset.sum_coe_sort nu.cells (fun c:ℕ×ℕ=> f (ez (.snoc p h hs) c.1 c.2)),
    Finset.sum_coe_sort lam.cells (fun c:ℕ×ℕ=> f (ez p c.1 c.2))]
  rw [← Finset.sum_sdiff h.1]
  have hold:(∑ c ∈ lam.cells,f (ez (.snoc p h hs) c.1 c.2))=
      ∑ c ∈ lam.cells,f (ez p c.1 c.2):=by
    apply Zaj rfl
    intro c hc
    change (c.1,c.2) ∈ lam at hc
    rw [oF,if_pos hc]
  have ac4:(∑ c ∈ nu.cells\lam.cells,f (ez (.snoc p h hs) c.1 c.2))=
      (nu.cells.card-lam.cells.card)*f (a5 p).length:=by
    have hval (c:ℕ×ℕ) (hc:c ∈ nu.cells\lam.cells):
        ez (.snoc p h hs) c.1 c.2=(a5 p).length:=by
      obtain ⟨hn,hl⟩:=Finset.mem_sdiff.mp hc
      change (c.1,c.2) ∈ nu at hn
      change (c.1,c.2) ∉ lam at hl
      rw [oF,if_neg hl,if_pos hn]
    rw [Zaj rfl (fun c hc=> congrArg f (hval c hc))]
    simp only [Zci,Finset.card_sdiff_of_subset h.1,nsmul_eq_mul,Nat.cast_id]
  rw [hold,ac4,ZcM]
lemma VO {nu:YoungDiagram} (p:aT nu) (f:ℕ → ℕ):
    (∑ c:nu.cells,f (ez p c.val.1 c.val.2))=
      ∑ i:Fin nu.cells.card,f (aG p i):=by
  induction p with
  | empty=> simp only [ZdJ];simp
  | @snoc lam nu p h hs ih=>
    rw [P2,ID,ih]
end
section
lemma SH {nu:YoungDiagram} {d:ℕ} (p:aT nu)
    (e:Fin (a5 p).length ↪o Fin d) (f:Fin d → ℕ):
    (∑ c:nu.cells,f (boundedSemistandardCells (eJ e (dw p)) c))=
      ∑ i:Fin nu.cells.card,f (ey p e i):=by
  let g:ℕ → ℕ:=fun a=> if ha:a < (a5 p).length then f (e ⟨a,ha⟩) else 0
  have hl (c:nu.cells):f (boundedSemistandardCells (eJ e (dw p)) c)=
      g (ez p c.val.1 c.val.2):=by
    rw [congrFun (qc e (dw p)) c]
    dsimp only [g,Zbe]
    rw [dif_pos (stripChainTableau_bound p c.val.1 c.val.2 c.property)]
    rfl
  have hr (i:Fin nu.cells.card):f (ey p e i)=g (aG p i):=by
    dsimp only [g,ey]
    rw [dif_pos (dt p i)]
  calc
    _=∑ c:nu.cells,g (ez p c.val.1 c.val.2):=Zaj rfl (fun c _=> hl c)
    _=∑ i:Fin nu.cells.card,g (aG p i):=VO p g
    _=_:=Zaj rfl (fun i _=> (hr i).symm)
end
section
lemma TX {nu:YoungDiagram} {d B:ℕ} (hB:nu.cells.card ≤ B)
    (p:aT nu) (e:Fin (a5 p).length ↪o Fin d) (i:Fin nu.cells.card):
    r5 (HookContent.diagramStableCellIndex hB)
      (boundedSemistandardCells (eJ e (dw p)))
      ⟨i.val,by simpa only [ZdI] using i.isLt⟩=ey p e i:=by
  let index:=HookContent.diagramStableCellIndex hB
  let T:=eJ e (dw p)
  let label:=boundedSemistandardCells T
  let E:Fin nu.cells.card ≃ Fin (Zaa nu.cells):=finCongr (ZdI nu.cells).symm
  let f:Fin nu.cells.card → Fin d:=fun j=> r5 index label (E j)
  have hf:Monotone f:=by
    intro j k hjk
    exact sortedLetters_monotone index label (show E j ≤ E k from hjk)
  have hsum (g:Fin d → ℕ):(∑ j,g (f j))=∑ j,g (ey p e j):=by
    calc
      _=∑ j:Fin (Zaa nu.cells),g (r5 index label j):=E.sum_comp _
      _=∑ c:nu.cells,g (label c):=UT index label g
      _=_:=SH p e g
  have heq:=sorted_functions_eq_of_test_sums f (ey p e) hf (stripPhysicalColor_monotone p e) hsum
  exact congrFun heq i
end
section
namespace HookContent
open BooleanPrograms
lemma Dv {nu:YoungDiagram} {d B q:ℕ} (hB:nu.cells.card ≤ B)
    (hfit:d ≤ 2^q) (p:aT nu) (e:Fin (a5 p).length ↪o Fin d)
    (i:Fin nu.cells.card):
    (fun k=> sD
      (cm (B:=B) q (eJ e (dw p)))
      (.inl (m7 hB i,k)))=au q (ey p e i).val:=by
  change iM (cm (B:=B) q (eJ e (dw p)))
    (m7 hB i)=_
  have hvalid:=TW hB hfit
    (eJ e (dw p)) (m7 hB i)
    (show (m7 hB i).val < nu.cells.card from i.isLt)
  have hsort:=congrArg (fun a:Fin d=> au q a.val) (TX hB p e i)
  exact hvalid.trans hsort
lemma PX {nu:YoungDiagram} {d B q:ℕ} (hB:nu.cells.card ≤ B)
    (hfit:d ≤ 2^q) (p:aT nu) (e:Fin (a5 p).length ↪o Fin d)
    (i:Fin nu.cells.card) (c:HookGrid B):
    sD (cm (B:=B) q (eJ e (dw p)))
      (.inr (m7 hB i,c))=diagramHookGrid B (bW p i) c:=by
  let T:=eJ e (dw p)
  let j:=m7 hB i
  have hw:=Dv hB hfit p e i
  change iM (cm (B:=B) q T) j=au q (ey p e i).val at hw
  have hv:af (iM (cm (B:=B) q T) j)=(ey p e i).val:=by
    rw [hw]
    exact bL ((ey p e i).isLt.trans_le hfit)
  by_cases hc:(c.1.val,c.2.val) ∈ nu.cells
  · let a:nu.cells:=⟨(c.1.val,c.2.val),hc⟩
    have ha:diagramCellGrid hB a=c:=ZaA (Zak rfl) (Zak rfl)
    rw [← ha]
    apply Bool.eq_iff_iff.mpr
    rw [No hB hfit T a j,hv]
    change (boundedSemistandardCells T a).val < (ey p e i).val ↔
      decide ((a.val.1,a.val.2) ∈ (bW p i).cells)=true
    rw [decide_eq_true_eq,IE p e i]
    change T.val a.val.1 a.val.2 < (ey p e i).val ↔
      a.val ∈ fB T.val (ey p e i).val
    rw [k7]
    exact (and_iff_right a.property).symm
  · have hg:cm (B:=B) q T (.inl c)=false:=decide_eq_false hc
    have hb:diagramHookGrid B (bW p i) c=false:=
      decide_eq_false (fun h=> hc (Yv p i h))
    change fc (ra _ _)=_
    change fc (cm (B:=B) q T (.inl c)=true ∧ _)=_
    rw [hg,hb]
    apply Bool.eq_false_iff.mpr
    intro hh
    exact Bool.false_ne_true ((eC _).mp hh).1
end HookContent
end
section
lemma zf {nu:YoungDiagram} {d:ℕ} (A:Finset (Fin d))
    (p:ji nu A.card):
    bz nu d ⟨A,p⟩=
      eJ (fQ A p) (dw p.val):=by
  change expandSemistandard ⟨A,stripChainAtLengthTableau p⟩=_
  apply boundedSemistandardCells_injective nu d
  funext c
  rw [expandSemistandard_cells,congrFun (qc (fQ A p) (dw p.val)) c]
  apply congrArg (fun j:Fin A.card=> ((A.orderIsoOfFin rfl) j).val)
  apply Zak
  rfl
end
section
open Matrix
lemma EZ {v w:ℕ} {T:Type} [Fintype T]
    (e:Fin v ↪ Fin w) (U:Op (Bits v)) (x:Bits w) (a:Bits v)
    (c:T → ℂ) (y:T → Bits v) (z:T → Bits w)
    (hx:(fun i=> x (e i))=a)
    (hy:∀ t,(fun i=> z t (e i))=y t)
    (henv:∀ t,(fun j:aS e=> z t j.val)=(fun j:aS e=> x j.val))
    (h:U*ᵥbasisColumn a=∑ t,c t •ak (y t)):
    aP e U*ᵥbasisColumn x=∑ t,c t •ak (z t):=by
  have H:=w6 e (fun j:aS e=> x j.val) U a c y h
  have abM:aJ e (fun j:aS e=> x j.val) a=x:=by
    apply (aU e).injective
    rw [aR,vb,hx]
  rw [abM] at H
  refine H.trans ?_
  apply Zaj rfl
  intro t _
  apply congrArg (fun b:Bits w=> c t •ak b)
  apply (aU e).injective
  rw [aR,vb,hy t,henv t]
lemma XC {v w:ℕ} (e:Fin v ↪ Fin w) (U:Op (Bits v))
    (x z:Bits w) (a b:Bits v)
    (hx:(fun i=> x (e i))=a) (hz:(fun i=> z (e i))=b)
    (henv:(fun j:aS e=> z j.val)=(fun j:aS e=> x j.val))
    (h:U*ᵥbasisColumn a=ak b):
    aP e U*ᵥbasisColumn x=ak z:=by
  have H:=EZ (T:=Unit) e U x a (fun _=> 1)
    (fun _=> b) (fun _=> z) hx (fun _=> hz) (fun _=> henv) (by simpa using h)
  simpa using H
end
section
open Matrix
open BooleanPrograms GTAlternating.Bases
lemma schurOutputGTUnitary_source {nu:YoungDiagram} (p:aT nu)
    (hn:0 < nu.cells.card) {r:ℕ} (color:Fin nu.cells.card → Bits r)
    (Q:Bits (nu.cells.card*((qubits nu.cells.card+1)+(qubits nu.cells.card+1))))
    (F:dB nu.cells.card → Bool):
    (sj nu.cells.card r hn:Op (Bits (bo nu.cells.card r)))*ᵥ
      ak (d3 (gB color) Q F
        (ag (al (diagramHookGrid nu.cells.card nu)) (fun _=> false))
        (fun j=> al (diagramHookGrid nu.cells.card (bW p j))) (fun _=> hO nu.cells.card))=
    ∑ T:SYT nu,bB p nu.cells.card le_rfl T •ak
      (d3 (gB color) Q F
        (ag (al (diagramHookGrid nu.cells.card ⊥)) (fun _=> false))
        (fun j=> al (diagramHookGrid nu.cells.card (bW p j)))
        (fun j=> kI nu.cells.card (T.val.val j))):=by
  apply EZ (jq nu.cells.card r)
    (c6 (i5 nu.cells.card nu.cells.card r)
      (gd nu.cells.card nu.cells.card hn):
        Op (Bits (pv nu.cells.card nu.cells.card (aC nu.cells.card) r)))
  · simpa only [qm] using CF (gB color) Q F
      (ag (al (diagramHookGrid nu.cells.card nu)) (fun _=> false))
      (fun j=> al (diagramHookGrid nu.cells.card (bW p j))) (fun _=> hO nu.cells.card)
  · intro T
    simpa only [qm] using CF (gB color) Q F
      (ag (al (diagramHookGrid nu.cells.card ⊥)) (fun _=> false))
      (fun j=> al (diagramHookGrid nu.cells.card (bW p j)))
      (fun j=> kI nu.cells.card (T.val.val j))
  · intro T
    exact K3 _ _ _ _ _ _ _ _ _
  · exact Yt p nu.cells.card hn le_rfl color
end
section
open Matrix
open BooleanPrograms QAlgorithms.Papers.Independent.Renew46.P26
lemma Bn {n r:ℕ} (w:rG n (qubits n+1)):
    g4 n r (Zaf _ w)=Zaf _ (pd w):=by
  simp only [g4,Zbz,ZbB,
    Zas,Zah]
lemma Aj {n r:ℕ} (beta:Bits (n*r))
    (Q:Bits (n*((qubits n+1)+(qubits n+1)))) (F:dB n → Bool)
    (shared:Bits (dq n)) (base:Fin n → Bits (n*n))
    (H:Fin n → Bits ((qubits n+1)+(qubits n+1))):
    (fun i=> d3 beta Q F shared base H (g4 n r i))=
      aI (Zaf _) (eX (gB H) F (fun i:PEmpty=> nomatch i)):=by
  funext i
  obtain ⟨w,rfl⟩:=(Zaf (rG n (qubits n+1))).surjective i
  rw [Bn,xm]
  simp only [aI,ZaQ,Zah]
  rcases w with i|((i|i)|i)
  · simp only [pd,cF,eX,Zbt,gB]
  · rfl
  · rfl
  · exact PEmpty.elim i
lemma Gz {n r:ℕ} (beta:Bits (n*r))
    (Q:Bits (n*((qubits n+1)+(qubits n+1)))) (F F':dB n → Bool)
    (shared:Bits (dq n)) (base:Fin n → Bits (n*n))
    (H H':Fin n → Bits ((qubits n+1)+(qubits n+1))):
    (fun j:aS (g4 n r)=> d3 beta Q F shared base H j.val)=
      (fun j:aS (g4 n r)=> d3 beta Q F' shared base H' j.val):=by
  funext j
  obtain ⟨w,hw⟩:=(Zaf (cU n r)).surjective j.val
  have hnot:∀ v:rG n (qubits n+1),pd v≠w:=by
    intro v hv
    have H:=Bn (r:=r) v
    rw [hv,hw] at H
    exact j.property _ H
  rw [← hw,xm,xm]
  cases w with
  | inl w=>
    rcases w with i|(i|(i|(i|(v|i))))
    all_goals try rfl
    rcases v with p|(p|(p|(p|p)))
    · rfl
    · rfl
    · exact (hnot (.inr (.inl (.inl p))) rfl).elim
    · exact (hnot (.inr (.inl (.inr p))) rfl).elim
    · rfl
  | inr w=>
    rcases w with i|(i|i)
    · rfl
    · rfl
    · exact (hnot (.inl (finProdFinEquiv i)) (by simp only [pd,Zah])).elim
lemma IF (n:ℕ) (c:ℕ×ℕ):
    kI n c=eh (qubits n+1) c:=by
  funext j
  refine Zao (fun j=> ?_) (fun j=> ?_) j
  · simp only [kI,registerFiber_prefix_apply,eh,ZaS]
  · simp only [kI,wU,eh,ZaT]
lemma OK {n:ℕ} (T:YoungTableau n):
    gB (fun j=> kI n (T.val j))=bb (qubits n+1) T:=by
  funext i
  rw [gB,IF]
  rfl
end
section
open Matrix
open BooleanPrograms QAlgorithms.Papers.Independent.Renew46.P26
lemma J6 {n r:ℕ} (hq:n ≤ 2^(qubits n+1)) (T:YoungTableau n)
    (beta:Bits (n*r)) (Q:Bits (n*((qubits n+1)+(qubits n+1))))
    (shared:Bits (dq n)) (base:Fin n → Bits (n*n)):
    (nU n r:Op (Bits (bo n r)))*ᵥ
      ak (d3 beta Q (fun _=> false) shared base (fun j=> kI n (T.val j)))=
      ak (d3 beta Q (gu T) shared base (fun _ _=> false)):=by
  apply XC (g4 n r)
    (ah (nQ n (qubits n+1)):
      Op (Bits (lx n (qubits n+1))))
    _ _ (s5 (qubits n+1) T) (sO (qubits n+1) T)
  · rw [Aj,OK]
    rfl
  · rw [Aj]
    rfl
  · exact Gz _ _ _ _ _ _ _ _
  · rw [de,JO hq T]
end
section
open Matrix
open BooleanPrograms GTAlternating.Bases
lemma Hx {nu:YoungDiagram} (p:aT nu)
    (hn:0 < nu.cells.card) {r:ℕ} (color:Fin nu.cells.card → Bits r)
    (Q:Bits (nu.cells.card*((qubits nu.cells.card+1)+(qubits nu.cells.card+1)))):
    (i7 nu.cells.card r hn:Op (Bits (bo nu.cells.card r)))*ᵥ
      ak (d3 (gB color) Q (fun _=> false)
        (ag (al (diagramHookGrid nu.cells.card nu)) (fun _=> false))
        (fun j=> al (diagramHookGrid nu.cells.card (bW p j))) (fun _=> hO nu.cells.card))=
    ∑ T:SYT nu,bB p nu.cells.card le_rfl T •ak
      (d3 (gB color) Q (gu T.val)
        (ag (al (diagramHookGrid nu.cells.card ⊥)) (fun _=> false))
        (fun j=> al (diagramHookGrid nu.cells.card (bW p j)))
        (fun _ _=> false)):=by
  rw [i7,ZbA,← Zap,
    schurOutputGTUnitary_source,Zbs]
  simp only [Zba]
  apply Zaj rfl
  intro T _
  rw [J6 (gw nu.cells.card).le]
end
section
open BooleanPrograms QAlgorithms.Papers.Independent.Renew46.P26
lemma schurOutputCosetPack_environment {n r:ℕ} (x y:Bits (aD n r (qubits n+1)))
    (shared:Bits (dq n)) (base:Fin n → Bits (n*n))
    (H:Fin n → Bits ((qubits n+1)+(qubits n+1))):
    (fun j:aS (c0 n r)=> lV x shared base H j.val)=
      (fun j:aS (c0 n r)=> lV y shared base H j.val):=by
  funext j
  obtain ⟨w,hw⟩:=(Zaf (cU n r)).surjective j.val
  cases w with
  | inl w=>
    exact (j.property (Zaf _ w) ((sH w).trans hw)).elim
  | inr w=>
    rw [← hw]
    simp only [lV,aI,ZaQ,Zah,ZaP]
lemma Mf {n r:ℕ} (beta:Bits (n*r)) (Q R:YoungTableau n)
    (shared:Bits (dq n)) (base:Fin n → Bits (n*n))
    (H:Fin n → Bits ((qubits n+1)+(qubits n+1))):
    d3 beta (bb (qubits n+1) Q) (gu R) shared base H=
      lV (ga beta Q R) shared base H:=by
  funext i
  obtain ⟨w,rfl⟩:=(Zaf (cU n r)).surjective i
  rw [xm]
  simp only [lV,aI,ZaQ,Zah]
  cases w with
  | inl w=>
    simp only [Zbt,ga,l9]
    rcases w with i|(i|(i|(i|(v|i))))
    · rfl
    · rfl
    · rfl
    · simp only [cF,gb,ZaQ,ZaP,
        bu,a_]
    · rcases v with p|(p|(p|(p|p)))
      · simp only [cF,gb,ZaQ,ZaP,
          bu,a_,dif_pos p.1.isLt,bb,Zah]
      · simp only [cF,gb,ZaQ,ZaP,
          bu,a_]
        simp only [decide_eq_true_eq.mpr p.1.isLt]
      · obtain ⟨j,c⟩:=p
        simp only [cF,gb,ZaQ,ZaP,
          bu,a_,dif_pos j.isLt,gu]
      · obtain ⟨j,c⟩:=p
        simp only [cF,gb,ZaQ,ZaP,
          bu,a_,dif_pos j.isLt,gu]
      · simp only [cF,gb,ZaQ,ZaP,
          bu,a_]
    · rfl
  | inr w=> rcases w with w|(w|w) <;> rfl
end
section
open Matrix
open scoped ComplexConjugate
lemma GM {L B:Type} [Fintype L] [DecidableEq L] [Fintype B] [DecidableEq B]
    (d:L → ℕ) (A:L → Type) [∀ l,Fintype (A l)] [∀ l,DecidableEq (A l)]
    (label:(l:L) → A l → B) (V:(l:L) → Matrix (Fin (d l)) (A l) ℂ)
    (l:L) (i:Fin (d l)) (a:A l):
    dE d A label V*ᵥbasisColumn ⟨l,i,a⟩=
      ∑ j:Fin (d l),star (V l j a) •ak (label l a,⟨l,i,j⟩):=by
  rw [matrix_mulVec_basisColumn]
  funext z
  obtain ⟨b,m,k,t⟩:=z
  simp only [dE,cy,bP,
    Zcn,Zco,smul_eq_mul,ak]
  by_cases hl:m=l
  · subst m
    simp only [ZcK,Zam,ZbL,
      Zbc,Zem,starRingEnd_apply,ZbM,Sigma.mk.inj_iff,heq_eq_eq,true_and]
    by_cases hb:b=label l a <;> by_cases hk:k=i <;> simp [hb,hk,eq_comm]
  · have hml:∀ j:Fin (d l),(⟨m,k,t⟩:ds d)≠⟨l,i,j⟩:=fun j he=> hl (congrArg ZcI he)
    simp only [Zdt _ _ _ hl,ite_self]
    simp [hml,ZbM]
lemma LF {L B Z:Type} [Fintype L] [DecidableEq L]
    [Fintype B] [DecidableEq B] [Fintype Z] [DecidableEq Z]
    (d:L → ℕ) (A:L → Type) [∀ l,Fintype (A l)] [∀ l,DecidableEq (A l)]
    (label:(l:L) → A l → B) (V:(l:L) → Matrix (Fin (d l)) (A l) ℂ)
    (e:B×ds d ↪ Z) (l:L) (i:Fin (d l)) (a:A l):
    (aa e*dE d A label V)*ᵥbasisColumn ⟨l,i,a⟩=
      ∑ j:Fin (d l),star (V l j a) •ak (e (label l a,⟨l,i,j⟩)):=by
  rw [← Zap,GM,Zbs]
  simp only [Zba,inclusionMatrix_mulVec_basisColumn]
end
section
open Matrix
open scoped ComplexConjugate
open GTAlternating.Bases
lemma VP {nu:YoungDiagram} (p:aT nu)
    (B:ℕ) (hB:nu.cells.card ≤ B) (T:SYT nu):
    star (bB p B hB T)=bB p B hB T:=by
  induction p with
  | empty=> exact star_one ℂ
  | @snoc lam nu p h hs ih=>
    simp only [bB,ZbH,dotProduct,star_sum,star_mul,bV,
      Zcs,Zdi]
    apply Zaj rfl
    intro S _
    rw [← Zcs,ih,mul_comm]
end
section
open Matrix
open scoped ComplexConjugate
open GTAlternating.Bases
lemma J5 {n d:ℕ} (l:Shape n)
    (p:aB l.val d) (T:SYT l.val):
    e6 l d (aK l T) p=bB p.2.val n l.property.1.le T:=by
  simp only [e6,ZbZ,ZaY,Zah,
    ZfH,ZdU,oc]
lemma IM {n r d q:ℕ} (hfit:d ≤ 2^r) (hq:n ≤ 2^q)
    (l:Shape n) (Q:Fin (spechtDim l)) (p:aB l.val d):
    (aa (b_ n r d q hq)*bm n r d hfit)*ᵥ
      ak ⟨l,Q,p⟩=
      ∑ T:SYT l.val,bB p.2.val n l.property.1.le T •
        ak (b_ n r d q hq
          (dx hfit l p.1 p.2,⟨l,Q,aK l T⟩)):=by
  rw [bm,LF]
  rw [← (aK l).sum_comp
    (fun R=> star (e6 l d R p) •
      ak (b_ n r d q hq
        (dx hfit l p.1 p.2,⟨l,Q,R⟩)))]
  apply Zaj rfl
  intro T _
  rw [J5,VP]
end
section
open Matrix
lemma IN {n r:ℕ} (shared:Bits (dq n))
    (base:Fin n → Bits (n*n)) (H:Fin n → Bits ((qubits n+1)+(qubits n+1))):
    k8 (r:=r) shared base H=
      aJ (c0 n r)
        (fun j:aS (c0 n r)=>
          lV (fun _=> false) shared base H j.val):=by
  apply ZbT
  intro x
  apply (aU (c0 n r)).injective
  rw [aR]
  apply ZaA
  · exact sm x shared base H
  · exact schurOutputCosetPack_environment x (fun _=> false) shared base H
lemma NG {n r:ℕ} (U:Op (Bits (aD n r (qubits n+1))))
    (shared:Bits (dq n)) (base:Fin n → Bits (n*n))
    (H:Fin n → Bits ((qubits n+1)+(qubits n+1))):
    aP (c0 n r) U*aa (k8 shared base H)=
      aa (k8 shared base H)*U:=by
  rw [IN]
  exact liftWireMatrix_attach_intertwines _ _ _
end
section
open Matrix
open scoped ComplexConjugate
open BooleanPrograms GTAlternating.Bases
lemma schurOutputGTFormatUnitary_column {n r d:ℕ} (hn:0 < n) (hfit:d ≤ 2^r)
    (l:Shape n) (Q:Fin (spechtDim l)) (p:aB l.val d):
    (i7 n r hn:Op (Bits (bo n r)))*ᵥ
      ak (fa hfit l Q p)=
      (aa (f9 (r:=r) l p)*
        (aa (b_ n r d (qubits n+1)
          (gw n).le)*bm n r d hfit))*ᵥbasisColumn ⟨l,Q,p⟩:=by
  rw [← Zap,IM,Zbs]
  simp only [Zba,inclusionMatrix_mulVec_basisColumn,G9]
  rcases l with ⟨nu,Tm,wY⟩
  subst n
  have H:=Hx p.2.val hn
    (fun j=> au r (gF p.1 p.2 j).val)
    (bb (qubits nu.cells.card+1) (bg ⟨nu,rfl,wY⟩ Q))
  simpa only [fa,dx,bs,ZaQ,
    c_,pM,ZeO,id_eq,f9,
    k8,Zas,bg,
    Zah,dc,← Mf] using H
end
section
open BooleanPrograms GTAlternating.Bases
lemma DE {n:ℕ} (hn:0 < n) (l:Shape n) (j:Fin n):
    HookContent.padTableauPosition l.property.1.le (ZaI l.property.1.symm j)=nm hn j:=
  Zak rfl
lemma TQ {n r d:ℕ} (hn:0 < n) (hfit:d ≤ 2^r)
    (l:Shape n) (p:aB l.val d):
    (fun i:Fin (n*r)=> HookContent.tableauWeylData
      (HookContent.tableauSortInput (B:=n) r (bz l.val d p))
      (.inl (nm hn (finProdFinEquiv.symm i).1,(finProdFinEquiv.symm i).2)))=
      (dx hfit l p.1 p.2).val.val:=by
  funext i
  obtain ⟨⟨j,k⟩,rfl⟩:=(finProdFinEquiv:Fin n×Fin r ≃ _).surjective i
  simp only [Zah]
  simp only [dx,bs,ZaQ,c_,qm,pM]
  rw [zf]
  have H:=congrFun (HookContent.Dv l.property.1.le hfit p.2.val
    (fQ p.1 p.2) (ZaI l.property.1.symm j)) k
  rw [DE hn l j] at H
  exact H
lemma tableauWeylOutput_base {n r d:ℕ} (hn:0 < n) (hfit:d ≤ 2^r)
    (l:Shape n) (p:aB l.val d):
    (fun j:Fin n=> fun i:Fin (n*n)=> HookContent.tableauWeylData
      (HookContent.tableauSortInput (B:=n) r (bz l.val d p))
      (.inr (nm hn j,finProdFinEquiv.symm i)))=
      fun j=> al (diagramHookGrid n (bW p.2.val (ZaI l.property.1.symm j))):=by
  funext j i
  rw [zf]
  have H:=HookContent.PX l.property.1.le hfit p.2.val
    (fQ p.1 p.2) (ZaI l.property.1.symm j)
    ((finProdFinEquiv:Fin n×Fin n ≃ _).symm i)
  rw [DE hn l j] at H
  exact H
lemma Ez {n r d:ℕ} (hn:0 < n) (hfit:d ≤ 2^r)
    (l:Shape n) (p:aB l.val d):
    aI (Zaf _) (fE hn
      (HookContent.tableauSortInput (B:=n) r (bz l.val d p)))=
      d3 (dx hfit l p.1 p.2).val.val (fun _=> false) (fun _=> false)
        (ag (al (diagramHookGrid n l.val)) (fun _=> false))
        (fun j=> al (diagramHookGrid n (bW p.2.val (ZaI l.property.1.symm j))))
        (fun _ _=> false):=by
  have hs:(Zao (fun i:Fin (n*n)=>
      HookContent.tableauSortInput (B:=n) r (bz l.val d p)
        (.inl (finProdFinEquiv.symm i))) (fun _:Fin (qubits n+1)=> false))=
      ag (al (diagramHookGrid n l.val)) (fun _=> false):=by
    funext i
    refine Zao (fun j=> ?_) (fun j=> ?_) i
    · rw [ZaS,registerFiber_prefix_apply]
      rfl
    · rw [ZaT,wU]
  simp only [fE,TQ hn hfit l p,
    tableauWeylOutput_base hn hfit l p,hs,d3]
end
section
lemma F3 {v w:ℕ} (e:Fin v ↪ Fin w) (i:Fin v):
    h5 e (.inl i)=e i:=by
  simp only [h5,Zbi,Equiv.sumCongr_apply,Sum.map_inl,Equiv.sumCompl_apply_inl,
    Function.Embedding.toEquivRange_apply]
lemma F1 {v w:ℕ} (e:Fin v ↪ Fin w) (i:aS e):
    h5 e (.inr i)=i.val:=by
  simp only [h5,Zbi,Equiv.sumCongr_apply,Sum.map_inr,Equiv.sumCompl_apply_inr,
    unselectedComplementEquiv,Equiv.subtypeEquivRight_apply]
lemma CD {v w₀ w₁:ℕ} (e₀:Fin v ↪ Fin w₀) (e₁:Fin v ↪ Fin w₁) (i:Fin v):
    bU e₀ e₁ (e₀ i)=cj e₀ e₁ (e₁ i):=by
  have he:(h5 e₀).symm (e₀ i)=.inl i:=
    (h5 e₀).symm_apply_eq.mpr (F3 e₀ i).symm
  simp only [bU,cj,Zbz,ZbB,he,
    Function.Embedding.sumMap,Zas,Sum.map_inl,Function.Embedding.inl_apply]
lemma yN {v w₀ w₁:ℕ} (e₀:Fin v ↪ Fin w₀) (e₁:Fin v ↪ Fin w₁) (i:aS e₀):
    bU e₀ e₁ i.val=Zaf _ (.inr i:oU e₀ e₁):=by
  have he:(h5 e₀).symm i.val=.inr i:=
    (h5 e₀).symm_apply_eq.mpr (F1 e₀ i).symm
  simp only [bU,Zbz,ZbB,he,
    Function.Embedding.sumMap,Zas,Sum.map_inr,Function.Embedding.refl_apply]
lemma sharedRegisterWidth_le {v w₀ w₁:ℕ} (e₀:Fin v ↪ Fin w₀) (e₁:Fin v ↪ Fin w₁):
    mw e₀ e₁ ≤ w₁+w₀:=by
  have h:=ZfG (fun j:aS e₀=> j.val) Subtype.val_injective
  simpa only [mw,oU,Zck,Zan] using Zcu h w₁
end
section
lemma xO {n r:ℕ} (i:Fin (n*((qubits n+1)+(qubits n+1)))):
    g3 n r i=Zaf _ (.inl (hZ i):cU n r):=by
  simp only [g3,Zbz,b2,
    Zas,c0,ZbB,Zah,
    Function.Embedding.inl_apply]
lemma AQ {n r:ℕ} (Q:Bits (n*((qubits n+1)+(qubits n+1)))):
    (fun i=> bk Q (g3 n r i))=Q:=by
  funext i
  rw [xO]
  simp only [bk,aI,ZaQ,Zah,
    dV,hZ,qH,Zbu]
lemma zq {n r:ℕ} (Q:Bits (n*((qubits n+1)+(qubits n+1)))):
    (fun j:aS (g3 n r)=> bk Q j.val)=fun _=> false:=by
  funext j
  obtain ⟨w,hw⟩:=(Zaf (cU n r)).surjective j.val
  have hnot:∀ i,.inl (hZ i)≠w:=by
    intro i hi
    exact j.property i ((xO i).trans (congrArg (Zaf _) hi |>.trans hw))
  rw [← hw]
  simp only [bk,aI,ZaQ,Zah]
  cases w with
  | inl w=>
    rcases w with i|(i|(i|(i|(v|i))))
    all_goals try rfl
    rcases v with p|(p|(p|(p|p)))
    · exact (hnot (finProdFinEquiv p) (by simp only [hZ,qH,Zah])).elim
    all_goals rfl
  | inr w=> rfl
lemma ND {n r:ℕ} (Q:Bits (n*((qubits n+1)+(qubits n+1)))):
    bk (r:=r) Q=aJ (g3 n r) (fun _=> false) Q:=by
  apply (aU (g3 n r)).injective
  rw [aR]
  exact ZaA (AQ Q) (zq Q)
lemma Rv {n r:ℕ} (beta:Bits (n*r))
    (Q:Bits (n*((qubits n+1)+(qubits n+1)))) (F:dB n → Bool)
    (shared:Bits (dq n)) (base:Fin n → Bits (n*n))
    (H:Fin n → Bits ((qubits n+1)+(qubits n+1))):
    (fun i=> ZaG (bk Q i)
      (d3 beta (fun _=> false) F shared base H i))=
      d3 beta Q F shared base H:=by
  funext i
  obtain ⟨w,rfl⟩:=(Zaf (cU n r)).surjective i
  rw [xm,xm]
  simp only [bk,aI,ZaQ,Zah]
  cases w with
  | inl w=>
    rcases w with i|(i|(i|(i|(v|i))))
    · simp only [dV,cF,ZbO]
    · simp only [dV,cF,ZbO]
    · simp only [dV,cF,ZbO]
    · simp only [dV,cF,ZbO]
    · rcases v with p|(p|(p|(p|p)))
      all_goals simp only [dV,cF,ZbO,ZdV]
    · simp only [dV,cF,ZbO]
  | inr w=> rcases w with i|(i|i) <;> simp only [dV,cF,ZbO]
end
section
open Matrix
open BooleanPrograms
lemma Xq (n:ℕ):hO n=(fun _=> false):=by
  funext i
  refine Zao (fun j=> ?_) (fun j=> ?_) i
  · exact registerFiber_prefix_apply (fun _=> false) (fun _=> false) j
  · exact wU (fun _=> false) (fun _=> false) j
lemma Fq {n r d:ℕ} (hn:0 < n) (hfit:d ≤ 2^r)
    (l:Shape n) (Q:Fin (spechtDim l)) (p:aB l.val d):
    j1 n r hn
      (aI (Zaf _)
        (eX (HookContent.tableauSortInput (B:=n) r (bz l.val d p))
          (dV (bb (qubits n+1) (bg l Q)))
          (fun i:PEmpty=> nomatch i)))=
      aI (Zaf _)
        (eX (HookContent.tableauSortInput (B:=n) r (bz l.val d p))
          ((aI (Zaf (cU n r))).symm (fa hfit l Q p))
          (fun i:PEmpty=> nomatch i)):=by
  have Hdata:=Ez hn hfit l p
  have H:=Rv (dx hfit l p.1 p.2).val.val
    (bb (qubits n+1) (bg l Q)) (fun _=> false)
    (ag (al (diagramHookGrid n l.val)) (fun _=> false))
    (fun j=> al (diagramHookGrid n (bW p.2.val (ZaI l.property.1.symm j))))
    (fun _ _=> false)
  rw [← Hdata] at H
  have aeo:fa hfit l Q p=
      d3 (dx hfit l p.1 p.2).val.val
        (bb (qubits n+1) (bg l Q)) (fun _=> false)
        (ag (al (diagramHookGrid n l.val)) (fun _=> false))
        (fun j=> al (diagramHookGrid n (bW p.2.val (ZaI l.property.1.symm j))))
        (fun _ _=> false):=by simp only [fa,Xq]
  rw [← aeo] at H
  rw [j1,zW]
  congr 1
  funext w
  rcases w with w|(w|w)
  · rfl
  · have HH:=congrFun H (Zaf (cU n r) w)
    change ZaG
      (dV (bb (qubits n+1) (bg l Q)) w)
      (fE hn
        (HookContent.tableauSortInput (B:=n) r (bz l.val d p)) w)=
      fa hfit l Q p (Zaf (cU n r) w)
    simpa only [q5,eX,Zbt,ZaP,bk,
      aI,ZaQ,Zah] using HH
  · exact PEmpty.elim w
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
lemma Kv {W X A:Type} [Fintype W] [DecidableEq W] [Fintype X] [Fintype A] [DecidableEq A]
    (V:Op W) (hV:Vᴴ*V=1) (E:Matrix W X ℂ) (J:Matrix W A ℂ) (S:Matrix X A ℂ)
    (hS:Sᴴ*S=1) (h:V*E=J*Sᴴ):Vᴴ*J=E*S:=by
  have hj:V*E*S=J:=by rw [h,Zad,hS,ZaO]
  calc
    Vᴴ*J=Vᴴ*(V*E*S):=by rw [hj]
    _=(Vᴴ*V)*E*S:=by simp only [Zad]
    _=E*S:=by rw [hV,ZaF]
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
end
section
open Matrix
open scoped ComplexConjugate
lemma Be {n r d:ℕ} (hn:0 < n) (hd:1 ≤ d)
    (hfit:d ≤ 2^r) (hq:n ≤ 2^(qubits n+1)):
    (cY n r hn:Op (Bits (aD n r (qubits n+1))))*
      aa (dy n r d (qubits n+1))=
      aa (b_ n r d (qubits n+1) hq)*
        bm n r d hfit*(bd n r d hfit)ᴴ:=by
  exact (concreteSchur_correctness hn hd hfit).2 hq
lemma LU {n r d:ℕ} (hn:0 < n) (hd:1 ≤ d)
    (hfit:d ≤ 2^r) (hq:n ≤ 2^(qubits n+1)):
    (cY n r hn:Op (Bits (aD n r (qubits n+1))))ᴴ*
      aa (b_ n r d (qubits n+1) hq)*bm n r d hfit=
      aa (dy n r d (qubits n+1))*bd n r d hfit:=by
  have H:=Kv (cY n r hn:Op (Bits (aD n r (qubits n+1))))
    (Matrix.mem_unitaryGroup_iff'.mp (cY n r hn).property)
    (aa (dy n r d (qubits n+1)))
    (aa (b_ n r d (qubits n+1) hq)*bm n r d hfit)
    (bd n r d hfit) (shapeStripSynthesis_isometry n r d hfit)
    (Be hn hd hfit hq)
  simpa only [Zad] using H
end
section
open Matrix
open scoped ComplexConjugate
lemma EO {n r d:ℕ} (hn:0 < n) (hd:1 ≤ d) (hfit:d ≤ 2^r)
    (l:Shape n) (Q:Fin (spechtDim l)) (p:aB l.val d):
    (fm n r hn:Op (Bits (bo n r)))*ᵥ
      ak (fa hfit l Q p)=
      (aa (f9 (r:=r) l p)*
        (aa (dy n r d (qubits n+1))*bd n r d hfit))*ᵥ
        ak ⟨l,Q,p⟩:=by
  let E:=aa (f9 (r:=r) l p)
  let F:=aa (b_ n r d (qubits n+1) (gw n).le)
  let J:=bm n r d hfit
  let U:=(cY n r hn:Op (Bits (aD n r (qubits n+1))))
  have hi:aP (c0 n r) Uᴴ*E=E*Uᴴ:=by
    exact NG (n:=n) (r:=r) Uᴴ
      (ag (al (diagramHookGrid n ⊥)) (fun _=> false))
      (fun j=> al (diagramHookGrid n (bW p.2.val (ZaI l.property.1.symm j))))
      (fun _ _=> false)
  have ht:aP (c0 n r) Uᴴ*(E*(F*J))=
      E*(aa (dy n r d (qubits n+1))*bd n r d hfit):=by
    calc
      _=(aP (c0 n r) Uᴴ*E)*(F*J):=by rw [Zad]
      _=(E*Uᴴ)*(F*J):=congrArg (fun M:Matrix (Bits (bo n r))
        (Bits (aD n r (qubits n+1))) ℂ=> M*(F*J)) hi
      _=E*(Uᴴ*F*J):=by simp only [Zad]
      _=_:=by rw [LU hn hd hfit (gw n).le]
  rw [fm,ZbA,← Zap,
    schurOutputGTFormatUnitary_column hn hfit,Zap]
  exact congrArg (fun M:Matrix (Bits (bo n r)) (gY n d) ℂ=>
    M*ᵥbasisColumn ⟨l,Q,p⟩) ht
end
section
open Matrix
open scoped ComplexConjugate
lemma Ey {n r d:ℕ} (hn:0 < n) (hd:1 ≤ d) (hfit:d ≤ 2^r)
    (l:Shape n) (Q:Fin (spechtDim l)) (p:aB l.val d):
    (fl n r hn:Op (Bits (aH n r)))*ᵥ
      ak (jk
        (HookContent.tableauSortInput (B:=n) r (bz l.val d p))
        (fun i:PEmpty=> nomatch i)
        (bk (r:=r) (bb (qubits n+1) (bg l Q))))=
    (aa (ia
      (HookContent.tableauSortInput (B:=n) r (bz l.val d p)) (fun i:PEmpty=> nomatch i))*
      (aa (f9 (r:=r) l p)*
        (aa (dy n r d (qubits n+1))*bd n r d hfit)))*ᵥ
      ak ⟨l,Q,p⟩:=by
  let control:=HookContent.tableauSortInput (B:=n) r (bz l.val d p)
  let rest:PEmpty → Bool:=fun i=> nomatch i
  let E:Matrix (Bits (aH n r)) (Bits (bo n r)) ℂ:=
    aa (ia (J:=cU n r) control rest)
  have hinit:j1 n r hn
      (jk (J:=cU n r) control rest (bk (r:=r) (bb (qubits n+1) (bg l Q))))=
      jk (J:=cU n r) control rest (fa hfit l Q p):=by
    have H:=Fq hn hfit l Q p
    have hin:jk (J:=cU n r) control rest
        (bk (r:=r) (bb (qubits n+1) (bg l Q)))=
        aI (Zaf (iI n r)) (eX control
          (dV (r:=r) (bb (qubits n+1) (bg l Q))) rest):=by
      simp only [jk,bk,aI,ZaQ,Zah]
    rw [hin]
    exact H
  let L:Op (Bits (aH n r)):=
    aP (eQ (HookContent.SlotFrameInput n r) (cU n r) PEmpty)
      (fm n r hn:Op (Bits (bo n r)))
  have hi:L*E=E*(fm n r hn:Op (Bits (bo n r))):=
    blockTargetEmbedding_intertwines control rest _
  rw [fl,ZbA,← Zap,de]
  refine (congrArg (fun z:Bits (aH n r)=> L*ᵥbasisColumn z) hinit).trans ?_
  have hsource:=EO hn hd hfit l Q p
  calc
    _=(L*E)*ᵥbasisColumn (fa hfit l Q p):=by
      rw [← Zap,inclusionMatrix_mulVec_basisColumn]
      rfl
    _=(E*(fm n r hn:Op (Bits (bo n r))))*ᵥ
        ak (fa hfit l Q p):=
      congrArg (fun M:Matrix (Bits (aH n r)) (Bits (bo n r)) ℂ=>
        M*ᵥbasisColumn (fa hfit l Q p)) hi
    _=_:=by
      rw [← Zap,hsource,Zap]
      rfl
end
section
lemma Kk (n r:ℕ):
    ai n r=(n*n+n)*r+(1+aH n r):=by
  simp only [ai,eI,Zck,ZaL,
    implementationChoice_card,Zan,Fintype.card_unit]
end
section
lemma finiteWireEncoding_apply {W:Type} {n:ℕ} (e:W ≃ Fin n) (x:W → Bool) (i:Fin n):
    aI e x i=x (e.symm i):=rfl
end
section
lemma Av {n r:ℕ} (choices:aE n×Fin r → Bool) (valid:Bool)
    (processor:Bits (aH n r)) (w:eI n r):
    gg choices valid processor (Zaf _ w)=
      Zbd choices (Zbd (fun _:Unit=> valid)
        ((aI (Zaf (iI n r))).symm processor)) w:=by
  simp only [gg,finiteWireEncoding_apply,Zah]
lemma Yo {n r:ℕ} (choices:aE n×Fin r → Bool) (valid:Bool)
    (processor:Bits (aH n r)):
    gg choices valid processor (Zaf _ (wh n r))=valid:=by
  rw [Av]
  rfl
lemma JG {n r:ℕ} (choices:aE n×Fin r → Bool) (valid:Bool)
    (processor:Bits (aH n r)) (w:iI n r):
    gg choices valid processor (Zaf _ (pB w))=
      processor (Zaf _ w):=by
  rw [Av]
  simp only [pB,ZaP,MJ]
lemma FU {n r:ℕ} (choices:aE n×Fin r → Bool) (valid:Bool)
    (processor:Bits (aH n r)):
    (fun i=> gg choices valid processor (eF n r i))=
      ag (fun _:Fin 1=> valid) processor:=by
  funext i
  refine Zao (fun j=> ?_) (fun j=> ?_) i
  · change gg choices valid processor (Zaf _ (ln (j.castAdd (aH n r))))=_
    simp only [ln,ZaS]
    rw [Yo,registerFiber_prefix_apply]
  · change gg choices valid processor (Zaf _ (ln (j.natAdd 1)))=_
    simp only [ln,ZaT]
    rw [JG,Zbu,wU]
lemma Dq {n r:ℕ} (choices:aE n×Fin r → Bool)
    (a b:Bool) (x y:Bits (aH n r)):
    (fun j:aS (eF n r)=> gg choices a x j.val)=
      (fun j:aS (eF n r)=> gg choices b y j.val):=by
  funext j
  obtain ⟨w,hw⟩:=(Zaf (eI n r)).surjective j.val
  rw [← hw,Av,Av]
  rcases w with c|(u|p)
  · rfl
  · have hu:u=():=ZcR _ _
    subst u
    exact (j.property ((0:Fin 1).castAdd (aH n r)) (by
      simpa only [eF,Zas,ln,ZaS,wh] using hw)).elim
  · exact (j.property ((Zaf (iI n r) p).natAdd 1) (by
      simpa only [eF,Zas,ln,ZaT,
        pB,Zah] using hw)).elim
end
section
lemma xK {n r:ℕ} (choices:aE n×Fin r → Bool) (valid:Bool)
    (shape:HookGrid n → Bool) (e3:HookGrid n×Fin r → Bool) (output:Bits (bo n r)):
    dW choices valid shape e3 output=
      aI (Zaf _) (iq choices valid shape e3 output):=by
  rw [dW,gg,jk,Zah]
  rfl
lemma xQ {n r:ℕ} (choices:aE n×Fin r → Bool) (valid:Bool)
    (shape:HookGrid n → Bool) (e3:HookGrid n×Fin r → Bool) (output:Bits (bo n r))
    (w:eI n r):
    dW choices valid shape e3 output (Zaf _ w)=
      iq choices valid shape e3 output w:=by
  rw [xK,finiteWireEncoding_apply,Zah]
lemma Xb {n r:ℕ} (choices:aE n×Fin r → Bool) (valid:Bool)
    (shape:HookGrid n → Bool) (e3:HookGrid n×Fin r → Bool) (output:Bits (bo n r)) (w:cU n r):
    dW choices valid shape e3 output (Zaf _ (td w))=
      output (Zaf _ w):=by
  rw [xQ]
  rfl
lemma Ge {n r:ℕ} (choices:aE n×Fin r → Bool) (valid:Bool)
    (shape:HookGrid n → Bool) (e3:HookGrid n×Fin r → Bool)
    (Q:Bits (n*((qubits n+1)+(qubits n+1)))):
    (fun i=> dW choices valid shape e3 (bk (r:=r) Q)
      (Zaf _ (pW i)))=Q:=by
  funext i
  rw [pW,Xb]
  have H:=congrFun (AQ (r:=r) Q) i
  rw [xO] at H
  exact H
end
section
open BooleanPrograms QAlgorithms.Papers.Independent.Renew46.P26
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma DC {n q:ℕ} (hq:n ≤ 2^q) (l:Shape n) (Q:Fin (spechtDim l)):
    m4 (bb q (bg l Q))=diagramHookGrid n l.val:=by
  funext c
  rw [m4,yL hq _ n le_rfl _
    ⟨c.1.isLt.trans_le hq,c.2.isLt.trans_le hq⟩,xe,nO]
  rfl
lemma Qc (n k:ℕ) (l:Shape n):
    m5 n k (diagramHookGrid n l.val)=decide (k < height l):=by
  by_cases hk:k < n
  · rw [m5,dif_pos hk]
    change decide ((k,0)∈l.val.cells)=decide (k < l.val.colLen 0)
    congr 1
    exact propext YoungDiagram.mem_iff_lt_colLen
  · have hh:¬k < height l:=by have H:=l.property.2;change height l ≤ n at H;omega
    simp only [m5,dif_neg hk,decide_eq_false hh]
lemma CE (n k:ℕ) (l:Shape n):
    n8 n k (diagramHookGrid n l.val)=decide (height l ≤ k):=by
  rw [n8,Qc]
  by_cases h:k < height l
  · simp only [decide_eq_true h,decide_eq_false (Nat.not_le_of_gt h),Bool.not_true]
  · simp only [decide_eq_false h,decide_eq_true (ZdN h),Bool.not_false]
end
section
namespace HookContent
open BooleanPrograms
lemma Md {nu:YoungDiagram} {B k q:ℕ} (hB:nu.cells.card ≤ B)
    (wY:nu.colLen 0 ≤ k) (hk:1 ≤ k) (hfit:k+B < 2^q) (slots:lG B k):
    rN (wu q (diagramHookGrid B nu) slots)=
      oV (B:=B) q (forward hB (ot hB wY slots)).1:=by
  rw [rN,Yx hB wY hfit,LS hB hk hfit]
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
lemma yI (hF:∀ x,1 ≤ F x)
    (hN:NaturalPolynomialBound F N) (hr:NaturalPolynomialBound F r) (hq:NaturalPolynomialBound F accuracy):
    NaturalPolynomialBound F (fun x=> a0 (N x) (r x) (accuracy x)):=by
  have hw:=wR hF hN hq
  unfold a0
  with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
lemma Ca (hF:∀ x,1 ≤ F x)
    (hN:NaturalPolynomialBound F N) (hr:NaturalPolynomialBound F r) (ha:NaturalPolynomialBound F accuracy):
    NaturalPolynomialBound F (fun x=> iV (N x) (r x) (accuracy x)):=by
  have hq:NaturalPolynomialBound F (fun x=> qubits (N x)+1):=by have hc:=hN.xE;unfold qubits;with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
  have hw:=yI hF hN hr hq
  have hc:=yx hF hN hq
  have hbase:NaturalPolynomialBound F (fun x=> N x+r x+accuracy x+2):=by with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
  have hp:=Er.comp (fun x=> (N x,r x,accuracy x)) hbase
  unfold iV
  with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
lemma AA (hF:∀ x,1 ≤ F x)
    (hN:NaturalPolynomialBound F N) (hr:NaturalPolynomialBound F r) (hm:NaturalPolynomialBound F m)
    (ha:NaturalPolynomialBound F accuracy):
    NaturalPolynomialBound F (fun x=> mE (N x) (r x) (m x) (accuracy x)):=by
  have hq:NaturalPolynomialBound F (fun x=> qubits (N x)+1):=by have hc:=hN.xE;unfold qubits;with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
  have hw:=yI hF hN hr hq
  have hp:NaturalPolynomialBound F (fun x=> accuracy x+(a0 (N x) (r x) (qubits (N x)+1)+2)*(2*m x)):=by
    with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
  have hc:=Ca hF hN hr hp
  unfold mE
  with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
end
section
open BooleanPrograms
variable {I:Type} {F n r q:I → ℕ}
lemma wW (hF:∀ x,1 ≤ F x)
    (hn:NaturalPolynomialBound F n) (hr:NaturalPolynomialBound F r) (hq:NaturalPolynomialBound F q):
    NaturalPolynomialBound F (fun x=> aD (n x) (r x) (q x)):=by
  have hw:=wR hF hn hq
  apply (show NaturalPolynomialBound F (fun x=> 2*(n x*r x)+3*(n x*q x)+ao (n x) (q x)) from by with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _).mono
  intro x
  rw [UM]
  unfold ao
  omega
lemma Et (hF:∀ x,1 ≤ F x)
    (hn:NaturalPolynomialBound F n) (hr:NaturalPolynomialBound F r) (hq:NaturalPolynomialBound F q):
    NaturalPolynomialBound F (fun x=> dI (n x) (r x) (q x)):=by
  have hw:=wW hF hn hr hq
  unfold dI oB ka s3
    mG iO ob
  with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
end
section
set_option maxHeartbeats 800000
variable {I:Type} {F N B c a:I → ℕ}
lemma Gp (hF:∀ x,1 ≤ F x)
    (hN:NaturalPolynomialBound F N) (hB:NaturalPolynomialBound F B) (hc:NaturalPolynomialBound F c):
    NaturalPolynomialBound F (fun x=>pv (N x) (B x) (aC (B x)) (c x)):=by
  have hq:=hB.xE
  unfold pv vV dR StripCleanupControl dq aC qubits
  simp only [Zck,ZaL,Zan]
  with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
end
section
lemma SN (n r:ℕ):
    bo n r=aD n r (qubits n+1)+
      (dq n+(n*(n*n)+n*((qubits n+1)+(qubits n+1)))):=by
  simp only [bo,cU,SchurOutputExtra,Zck,
    ZaL,Zan,aD]
lemma w3 {I:Type} {F n r:I → ℕ}
    (hF:∀ x,1 ≤ F x) (hn:NaturalPolynomialBound F n) (hr:NaturalPolynomialBound F r):
    NaturalPolynomialBound F (fun x=> bo (n x) (r x)):=by
  have hq:NaturalPolynomialBound F (fun x=> qubits (n x)+1):=by
    have hc:=hn.xE
    unfold qubits
    with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
  have hw:=wW hF hn hr hq
  have hs:NaturalPolynomialBound F (fun x=> dq (n x)):=by
    have hc:=hn.xE
    unfold dq aC qubits
    with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
  simp only [SN]
  with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
lemma zE {I:Type} {F n r accuracy:I → ℕ}
    (hF:∀ x,1 ≤ F x) (hn:NaturalPolynomialBound F n) (hr:NaturalPolynomialBound F r)
    (ha:NaturalPolynomialBound F accuracy):
    NaturalPolynomialBound F (fun x=> jr (n x) (r x) (accuracy x)):=by
  have hq:NaturalPolynomialBound F (fun x=> qubits (n x)+1):=by
    have hc:=hn.xE
    unfold qubits
    with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
  have hw:=w3 hF hn hr
  have hp:NaturalPolynomialBound F (fun x=> accuracy x+(bo (n x) (r x)+2)*2):=by with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
  have hs:=Gp hF hn hn hr
  have hgt:=Bm hF hn hn hp
  have hbase:NaturalPolynomialBound F (fun x=> n x+(qubits (n x)+1)+2):=by with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
  have hfmt:=Fr.comp (fun x=> (n x,qubits (n x)+1)) hbase
  dsimp only [jr]
  with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
end
section
variable {I:Type} {F n r accuracy:I → ℕ}
lemma Cr (hF:∀ x,1 ≤ F x)
    (hn:NaturalPolynomialBound F n) (hr:NaturalPolynomialBound F r) (ha:NaturalPolynomialBound F accuracy):
    NaturalPolynomialBound F (fun x=> jl (n x) (r x) (accuracy x)):=by
  have hq:NaturalPolynomialBound F (fun x=> qubits (n x)+1):=by have hc:=hn.xE;unfold qubits;with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
  have hw:=wW hF hn hr hq
  have ho:=Et hF hn hr hq
  have hs:=AA hF hn hr hn ha
  unfold jl
  with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
lemma DT (hF:∀ x,1 ≤ F x)
    (hn:NaturalPolynomialBound F n) (hr:NaturalPolynomialBound F r) (ha:NaturalPolynomialBound F accuracy):
    NaturalPolynomialBound F (fun x=> ny (n x) (r x) (accuracy x)):=by
  have hq:NaturalPolynomialBound F (fun x=> qubits (n x)+1):=by have hc:=hn.xE;unfold qubits;with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
  have hw:=wW hF hn hr hq
  have hp:NaturalPolynomialBound F (fun x=> accuracy x+(aD (n x) (r x) (qubits (n x)+1)+2)*3):=by with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
  have hc:=Cr hF hn hr hp
  unfold ny
  with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
end
section
lemma x7 {I:Type} {F n r accuracy:I → ℕ}
    (hF:∀ x,1 ≤ F x) (hn:NaturalPolynomialBound F n) (hr:NaturalPolynomialBound F r)
    (ha:NaturalPolynomialBound F accuracy):
    NaturalPolynomialBound F (fun x=> ib (n x) (r x) (accuracy x)):=by
  have hq:NaturalPolynomialBound F (fun x=> qubits (n x)+1):=by
    have hc:=hn.xE
    unfold qubits
    with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
  have hw:=wW hF hn hr hq
  have hp:NaturalPolynomialBound F
      (fun x=> accuracy x+(aD (n x) (r x) (qubits (n x)+1)+2)*2):=by with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
  have hm:NaturalPolynomialBound F (fun x=> 2*n x):=by with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
  have hc:=DT hF hn hr hp
  have hf:=Dp hF hn hm hp
  dsimp only [ib]
  with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
end
section
lemma y_ {I:Type} {F n r accuracy:I → ℕ}
    (hF:∀ x,1 ≤ F x) (hn:NaturalPolynomialBound F n) (hr:NaturalPolynomialBound F r)
    (ha:NaturalPolynomialBound F accuracy):
    NaturalPolynomialBound F (fun x=> gr (n x) (r x) (accuracy x)):=by
  have hw:=w3 hF hn hr
  have hp:NaturalPolynomialBound F (fun x=> accuracy x+(bo (n x) (r x)+2)*2):=by with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
  have hi:=x7 hF hn hr hp
  have hg:=zE hF hn hr hp
  dsimp only [gr]
  with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
end
section
lemma yl (n r:ℕ):
    aH n r=(n*n+n*n*r)+bo n r:=by
  simp only [aH,iI,dR,HookContent.SlotFrameInput,
    HookGrid,Zck,ZaL,Zan,Fintype.card_pempty,ZbG]
lemma Ac {I:Type} {F n r:I → ℕ}
    (hF:∀ x,1 ≤ F x) (hn:NaturalPolynomialBound F n) (hr:NaturalPolynomialBound F r):
    NaturalPolynomialBound F (fun x=> mh (n x) (r x)):=by
  have hw:=w3 hF hn hr
  have hi:NaturalPolynomialBound F (fun x=> aH (n x) (r x)):=by
    simp only [yl]
    with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
  have hbase:NaturalPolynomialBound F (fun x=> n x+r x+2):=by with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
  have hd:=HookContent.KQ.comp (fun x=> (n x,r x)) hbase
  unfold mh
  with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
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
lemma XN {n r:ℕ} (choices:aE n×Fin r → Bool) (valid:Bool)
    (processor:Bits (aH n r)):
    gg choices valid processor=
      aJ (eF n r) (vg choices)
        (ag (fun _:Fin 1=> valid) processor):=by
  apply (aU (eF n r)).injective
  rw [aR]
  exact ZaA (FU choices valid processor)
    (Dq choices valid false processor (fun _=> false))
lemma xg {n r:ℕ} (choices:aE n×Fin r → Bool) (valid:Bool)
    (processor:Bits (aH n r)):
    fw choices valid processor=gg choices valid processor:=
  (XN choices valid processor).symm
lemma y4 {n r:ℕ} (hn:0 < n)
    (choices:aE n×Fin r → Bool) (valid:Bool):
    (iY n r hn:Op (Bits (ai n r)))*
      aa (fw choices valid)=
      aa (fw choices valid)*
        (if valid then (fl n r hn:Op (Bits (aH n r))) else 1):=by
  rw [fw,← inclusion_mul_inclusion]
  change aP (eF n r)
      (aO (fl n r hn):Op (Bits (1+aH n r)))*
        (aa (aJ (eF n r) (vg choices))*
          aa (ag (fun _:Fin 1=> valid)))=_
  rw [← Zad,liftWireMatrix_attach_intertwines,Zad,flagControlledUnitary_fiber,← Zad]
lemma Oh {n r:ℕ} (hn:0 < n)
    (choices:aE n×Fin r → Bool) (processor:Bits (aH n r)):
    (iY n r hn:Op (Bits (ai n r)))*ᵥ
      ak (gg choices true processor)=
      aa (fw choices true)*ᵥ
        ((fl n r hn:Op (Bits (aH n r)))*ᵥbasisColumn processor):=by
  have H:=congrArg (fun M:Matrix (Bits (ai n r)) (Bits (aH n r)) ℂ=>
    M*ᵥbasisColumn processor) (y4 hn choices true)
  simpa only [← Zap,inclusionMatrix_mulVec_basisColumn,xg,if_true] using H
lemma MQ {n r:ℕ} (hn:0 < n)
    (choices:aE n×Fin r → Bool) (processor:Bits (aH n r)):
    (iY n r hn:Op (Bits (ai n r)))*ᵥ
      ak (gg choices false processor)=ak (gg choices false processor):=by
  have H:=congrArg (fun M:Matrix (Bits (ai n r)) (Bits (aH n r)) ℂ=>
    M*ᵥbasisColumn processor) (y4 hn choices false)
  simpa only [← Zap,inclusionMatrix_mulVec_basisColumn,xg,
    Zbf,if_false,ZbW] using H
end
section
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma QF {n r:ℕ} (choices:aE n×Fin r → Bool)
    (valid:Bool) (e3:HookGrid n×Fin r → Bool)
    (Q:Bits (n*((qubits n+1)+(qubits n+1)))):
    l5 n r (dW choices valid (fun _=> false) e3
      (bk (r:=r) Q))=
    dW choices valid (m4 Q) e3 (bk (r:=r) Q):=by
  have hr:(fun i=> iq choices valid (fun _=> false) e3
      (bk (r:=r) Q) (pW i))=Q:=by
    simpa only [xQ] using Ge choices valid (fun _=> false) e3 Q
  rw [xK,l5,d5,xK]
  congr 1
  funext w
  unfold eO
  rw [hr]
  rcases w with c|(u|((c|c)|(o|p)))
  all_goals try rfl
  · simp only [v3,iq,ZaP,Zbt,eX,
      tB,al,Zah,ZbO]
lemma dataValidPermutation_stage {n k r:ℕ} (choices:aE n×Fin r → Bool)
    (shape:HookGrid n → Bool) (e3:HookGrid n×Fin r → Bool)
    (output:Bits (bo n r)):
    l4 n k r (dW choices false shape e3 output)=
      dW choices (n8 n k shape) shape e3 output:=by
  have hr:(fun i=> iq choices false shape e3 output (wc i))=
      al shape:=by
    rfl
  rw [xK,l4,d5,xK]
  congr 1
  funext w
  unfold eO
  rw [hr]
  rcases w with c|(u|((c|c)|(o|p)))
  all_goals try rfl
  · simp only [vZ,iq,ZaP,Zbt,tA,
      ZbO]
    congr 1
    funext c
    simp only [jJ,al,Zah]
lemma Og {n r:ℕ} (choices:aE n×Fin r → Bool)
    (valid:Bool) (shape:HookGrid n → Bool) (output:Bits (bo n r)):
    kQ n r (dW choices valid shape (fun _=> false) output)=
      dW choices valid shape (je choices shape) output:=by
  have hr:(fun i=> iq choices valid shape (fun _=> false) output (t7 i))=
      aI (Zaf (HookContent.SlotFrameInput n r))
        (Zbd shape (fun p=> choices (.inl p.1,p.2))):=by
    funext i
    unfold t7
    rw [finiteWireEncoding_apply]
    cases (Zaf (HookContent.SlotFrameInput n r)).symm i <;> rfl
  rw [xK,kQ,d5,xK]
  congr 1
  funext w
  unfold eO
  rw [hr]
  rcases w with c|(u|((c|c)|(o|p)))
  all_goals try rfl
  · simp only [vI,sS,finiteWireEncoding_apply,Zah,
      iq,ZaP,Zbt,eX,ZbO,je]
lemma MP {n r:ℕ} (choices:aE n×Fin r → Bool)
    (processor:Bits (aH n r)):
    eV n r (gg choices true processor)=gg choices true processor:=by
  let x:eI n r → Bool:=Zbd choices
    (Zbd (fun _:Unit=> true)
      ((aI (Zaf (iI n r))).symm processor))
  have hflag:x (iT (0:Fin (1+n*r)))=true:=by
    change x (iT ((0:Fin 1).castAdd (n*r)))=true
    simp only [iT,ZaS]
    rfl
  have hf:kv n r (fun i=> x (iT i))=(fun _=> false):=by
    funext j
    simp only [kv,hflag,if_true]
  change o1 _ _ _ _ (aI (Zaf _) x)=_
  rw [d5]
  change aI (Zaf _) (eO _ _ _ x)=aI (Zaf _) x
  congr 1
  funext w
  unfold eO
  rw [hf]
  cases vu w <;> simp only [ZdV]
end
section
open Matrix
lemma R7 {n r:ℕ} (choices:aE n×Fin r → Bool):
    (ah (eV n r):Op (Bits (ai n r)))*
      aa (fw choices true)=aa (fw choices true):=by
  apply xL
  intro x
  rw [xg,MP]
lemma DP {n k r:ℕ} (choices:aE n×Fin r → Bool)
    (Q:Bits (n*((qubits n+1)+(qubits n+1)))):
    (ah (kQ n r):Op (Bits (ai n r)))*ᵥ
      ((ah (l4 n k r):Op (Bits (ai n r)))*ᵥ
        ((ah (l5 n r):Op (Bits (ai n r)))*ᵥ
          ak (dW choices false (fun _=> false) (fun _=> false) (bk (r:=r) Q))))=
      ak (dW choices (n8 n k (m4 Q)) (m4 Q)
        (je choices (m4 Q)) (bk (r:=r) Q)):=by
  rw [de,QF,de,
    dataValidPermutation_stage,de,Og]
lemma Dh {n k r:ℕ} (hn:0 < n) (hk:1 ≤ k)
    (hfit:k ≤ 2^r) (hq:n ≤ 2^(qubits n+1))
    (choices:aE n×Fin r → Bool) (l:Shape n) (wY:height l ≤ k)
    (Q:Fin (spechtDim l)) (p:aB l.val k)
    (Zv:je choices (diagramHookGrid n l.val)=
      HookContent.tableauGridCode (B:=n) r (bz l.val k p)):
    (bf n k r hn:Op (Bits (ai n r)))*ᵥ
      ak (dW choices false (fun _=> false) (fun _=> false)
        (bk (r:=r) (bb (qubits n+1) (bg l Q))))=
    (aa (fw choices true)*
      ((aa (ia (J:=cU n r)
        (HookContent.tableauSortInput (B:=n) r (bz l.val k p)) (fun i:PEmpty=> nomatch i))*
        (aa (f9 (r:=r) l p)*
          (aa (dy n r k (qubits n+1))*bd n r k hfit))):
        Matrix (Bits (aH n r)) (gY n k) ℂ))*ᵥ
        ak ⟨l,Q,p⟩:=by
  have hc:=DP (k:=k) choices
    (bb (qubits n+1) (bg l Q))
  rw [DC hq,CE,decide_eq_true wY,Zv] at hc
  change ((ah (eV n r):Op (Bits (ai n r)))*
    ((iY n r hn:Op (Bits (ai n r)))*
      ((ah (kQ n r):Op (Bits (ai n r)))*
        ((ah (l4 n k r):Op (Bits (ai n r)))*
          ((ah (l5 n r):Op (Bits (ai n r)))*1)))))*ᵥ_=_
  rw [ZaO]
  conv_lhs=> simp only [← Zap]
  rw [hc]
  change (ah (eV n r):Op (Bits (ai n r)))*ᵥ
    ((iY n r hn:Op (Bits (ai n r)))*ᵥ
      ak (gg choices true _))=_
  rw [Oh,Zap,R7]
  rw [← Zap]
  apply congrArg (fun v=> aa (fw choices true)*ᵥv)
  exact Ey hn hk hfit l Q p
end
section
open Matrix
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma dataSpechtStageEmbedding_apply {n r:ℕ} (choices:aE n×Fin r → Bool)
    (valid:Bool) (shape:HookGrid n → Bool) (e3:HookGrid n×Fin r → Bool)
    (Q:Bits (n*((qubits n+1)+(qubits n+1)))):
    nZ choices valid shape e3 Q=
      dW choices valid shape e3 (bk (r:=r) Q):=by
  change fw choices valid (jk _ _ _)=_
  rw [xg,← ND]
  rfl
lemma Ps {n r:ℕ} (choices:aE n×Fin r → Bool)
    (shape:HookGrid n → Bool) (e3:HookGrid n×Fin r → Bool)
    (Q:Bits (n*((qubits n+1)+(qubits n+1)))) (j:Fin (n*r)):
    eV n r (dW choices false shape e3 (bk (r:=r) Q))
      (e8 n r j)=choices (.inr (finProdFinEquiv.symm j).1,(finProdFinEquiv.symm j).2):=by
  let x:=iq choices false shape e3 (bk (r:=r) Q)
  have hflag:x (iT (0:Fin (1+n*r)))=false:=by
    change x (iT ((0:Fin 1).castAdd (n*r)))=false
    simp only [iT,ZaS]
    rfl
  have hraw:x (ry j)=false:=by
    change bk (r:=r) Q (Zaf _ (.inl (vJ j)))=false
    rw [bk,finiteWireEncoding_apply,Zah]
    rfl
  rw [xK,eV,d5]
  change aI (Zaf _) (eO _ _ _ x)
    (Zaf _ (ry j))=_
  rw [finiteWireEncoding_apply,Zah]
  change ZaG (x (ry j))
    (kv n r (fun i=> x (iT i)) j)=_
  rw [hraw]
  simp only [ZbO,kv,hflag,if_false,iT,ZaT]
  rfl
lemma Wv {n r:ℕ} (choices:aE n×Fin r → Bool)
    (shape:HookGrid n → Bool) (e3:HookGrid n×Fin r → Bool)
    (Q:Bits (n*((qubits n+1)+(qubits n+1)))) (j:Fin (n*r)):
    tC choices shape e3 Q (e8 n r j)=
      choices (.inr (finProdFinEquiv.symm j).1,(finProdFinEquiv.symm j).2):=by
  change eV n r (nZ choices false shape e3 Q) _=_
  rw [dataSpechtStageEmbedding_apply]
  exact Ps choices shape e3 Q j
lemma Ed {n k r:ℕ} (hn:0 < n)
    (hq:n ≤ 2^(qubits n+1)) (choices:aE n×Fin r → Bool)
    (l:Shape n) (wY:k < height l) (Q:Fin (spechtDim l)):
    (bf n k r hn:Op (Bits (ai n r)))*ᵥ
      ak (dW choices false (fun _=> false) (fun _=> false)
        (bk (r:=r) (bb (qubits n+1) (bg l Q))))=
      ak (tC choices (diagramHookGrid n l.val)
        (je choices (diagramHookGrid n l.val))
        (bb (qubits n+1) (bg l Q))):=by
  have hc:=DP (k:=k) choices
    (bb (qubits n+1) (bg l Q))
  rw [DC hq,CE,
    decide_eq_false (Nat.not_le_of_gt wY)] at hc
  change ((ah (eV n r):Op (Bits (ai n r)))*
    ((iY n r hn:Op (Bits (ai n r)))*
      ((ah (kQ n r):Op (Bits (ai n r)))*
        ((ah (l4 n k r):Op (Bits (ai n r)))*
          ((ah (l5 n r):Op (Bits (ai n r)))*1)))))*ᵥ_=_
  rw [ZaO]
  conv_lhs=> simp only [← Zap]
  rw [hc]
  change (ah (eV n r):Op (Bits (ai n r)))*ᵥ
    ((iY n r hn:Op (Bits (ai n r)))*ᵥ
      ak (gg choices false _))=_
  rw [MQ,de]
  congr 1
  exact congrArg (eV n r) (dataSpechtStageEmbedding_apply choices false _ _ _).symm
end
section
open BooleanPrograms
lemma I2 {n k r:ℕ} (hk:1 ≤ k) (hfit:k+n < 2^r)
    (l:Shape n) (wY:height l ≤ k) (x:a4 n k):
    je (cq r x) (diagramHookGrid n l.val)=
      HookContent.tableauGridCode (B:=n) r
        (bz l.val k (fi l wY x)):=by
  rw [fi,Zbu]
  exact HookContent.Md l.property.1.le wY hk hfit
    (jd n k x).1
local instance (priority:=2000) ZO (n:ℕ):DecidableEq (HookGrid n):=Zdu _
lemma BG {n k:ℕ} (hn:0 < n) (hk:1 ≤ k)
    (l:Shape n) (wY:height l ≤ k) (f:aB l.val k → ℂ):
    (Zaa (a4 n k):ℂ)⁻¹*
      (∑ x:a4 n k,f (fi l wY x))=
      (Zaa (aB l.val k):ℂ)⁻¹*
        (∑ p:aB l.val k,f p):=by
  letI:Nonempty (a4 n k):=⟨fun i=> ⟨0,h8 hk i⟩⟩
  have Hchoice:=yf (jd n k)
    (fun slots=> f ((bz l.val k).symm
      (HookContent.forward l.property.1.le (HookContent.contentFromSlots l.property.1.le wY slots)).1))
  refine Hchoice.trans ?_
  have H:=HookContent.VT l.property.1.le hk wY
    (by change 0 < l.val.card;rw [l.property.1];exact hn) (fun T=> f ((bz l.val k).symm T))
  refine H.trans ?_
  rw [← ZcF (bz l.val k)]
  congr 1
  exact Equiv.sum_comp (bz l.val k).symm f
end
section
open Matrix
open scoped ComplexConjugate
lemma zc {a b c:Type} [Fintype a] [Fintype b] [Fintype c]
    [DecidableEq a] [DecidableEq b] [DecidableEq c]
    (X:Op (a×b)) (W:Matrix c b ℂ) (hW:Wᴴ*W=1):
    Zbr (Zam (1:Op a) W*X*(Zam (1:Op a) W)ᴴ)=
      Zbr X:=by
  simpa only [hW,Zam,Zen,Zdj,
    ZfF,ZaF] using lemma_B_1 X W W
end
section
open Matrix
open scoped ComplexConjugate
lemma Rs {L:Type} [Fintype L] [DecidableEq L]
    (A B:L → Type) [∀ l,Fintype (A l)] [∀ l,Fintype (B l)]
    (F:(l:L) → Matrix (B l) (A l) ℂ) (Y:Op (Σ l,A l)) (l:L):
    ix B (Zbq F*Y*(Zbq F)ᴴ) l=
      F l*ix A Y l*(F l)ᴴ:=by
  ext x y
  simp only [ix,Zav,ZaH,Zcz]
  rw [Zbw l]
  · simp only [ZcK]
    apply Zaj rfl
    intro a _
    apply congrArg (fun z:ℂ=> z*star (F l y a))
    rw [Zbw l]
    · simp only [ZcK]
    · intro k hk hne
      simp only [Zdt _ _ _ (Zbg hne),zero_mul,Zbh]
    · simp
  · intro k hk hne
    simp only [Zdt _ _ _ (Zbg hne),star_zero,mul_zero,Zbh]
  · simp
lemma Gs {L:Type} [Fintype L] [DecidableEq L]
    (A B C:L → Type) [∀ l,Fintype (A l)] [∀ l,Fintype (B l)] [∀ l,Fintype (C l)]
    [∀ l,DecidableEq (A l)] [∀ l,DecidableEq (B l)] [∀ l,DecidableEq (C l)]
    (W:(l:L) → Matrix (C l) (B l) ℂ) (hW:∀ l,(W l)ᴴ*W l=1)
    (Y:Op (Σ l,A l×B l)):
    d4 A C
      (Zbq (fun l=> Zam (1:Op (A l)) (W l))*Y*
        (Zbq (fun l=> Zam (1:Op (A l)) (W l)))ᴴ)=
      d4 A B Y:=by
  unfold d4
  apply congrArg Zbq
  funext l
  rw [Rs]
  exact zc _ (W l) (hW l)
end
section
open Matrix
open scoped Matrix ComplexConjugate
lemma y0 {A B:Type} [Fintype A] [Fintype B] (e:A ↪ B) (X:Op A) (x y:A):
    (aa e*X*(aa e)ᴴ) (e x) (e y)=X x y:=by
  simp only [Zav,ZaH,aa,e.injective.eq_iff,
    apply_ite,star_one,star_zero,ite_mul,mul_ite,one_mul,zero_mul,mul_one,mul_zero]
  simp
end
section
open Matrix
open scoped ComplexConjugate
lemma Ht {L:Type} [Fintype L] (A B:L → Type)
    [∀ l,Fintype (A l)] [∀ l,Fintype (B l)]
    {l m:L} (hlm:l≠m) (a:A l) (b:B m) (z:Σ l,A l×B l):
    aa (ik A B) (⟨l,a⟩,⟨m,b⟩) z=0:=by
  unfold aa
  rw [if_neg]
  intro he
  have h₁:l=z.1:=congrArg ZcI (congrArg ZaU he)
  have h₂:m=z.1:=congrArg ZcI (congrArg Zbb he)
  exact hlm (h₁.trans h₂.symm)
lemma CB {L:Type} [Fintype L] (A B:L → Type)
    [∀ l,Fintype (A l)] [∀ l,Fintype (B l)] (Z:Op (Σ l,A l×B l))
    {l m:L} (hlm:l≠m) (a:A l) (b:B m) (y:(Σ l,A l)×(Σ l,B l)):
    (aa (ik A B)*Z*(aa (ik A B))ᴴ)
      (⟨l,a⟩,⟨m,b⟩) y=0:=by
  simp only [Zav,Ht A B hlm,zero_mul,Zbh]
lemma OP {L:Type} [Fintype L] (A B:L → Type)
    [∀ l,Fintype (A l)] [∀ l,Fintype (B l)] (Z:Op (Σ l,A l×B l))
    {l m:L} (hlm:l≠m) (a:A l) (b:B m) (y:(Σ l,A l)×(Σ l,B l)):
    (aa (ik A B)*Z*(aa (ik A B))ᴴ)
      y (⟨l,a⟩,⟨m,b⟩)=0:=by
  simp only [Zav,ZaH,Ht A B hlm,
    star_zero,mul_zero,Zbh]
lemma O5 {L:Type} [Fintype L] [DecidableEq L] (A B:L → Type)
    [∀ l,Fintype (A l)] [∀ l,Fintype (B l)] (Z:Op (Σ l,A l×B l)):
    Zbr
      (aa (ik A B)*Z*(aa (ik A B))ᴴ)=
      d4 A B Z:=by
  ext ⟨l,a⟩ ⟨m,c⟩
  change (∑ z:Σ l,B l,_)=_
  rw [Zcz]
  by_cases hlm:l=m
  · subst m
    rw [Zbw l]
    · simp only [d4,ZcK,Zbr,
        ZdR,ix]
      apply Zaj rfl
      intro b _
      exact y0 (ik A B) Z ⟨l,a,b⟩ ⟨l,c,b⟩
    · intro k hk hkl
      simp only [CB A B Z (Zbg hkl),Zbh]
    · simp
  · rw [d4,Zdt _ _ _ hlm]
    apply ZcW
    intro k _
    by_cases hlk:l=k
    · subst k
      have hml:m≠l:=Zbg hlm
      simp only [OP A B Z hml,Zbh]
    · simp only [CB A B Z hlk,Zbh]
end
section
open Matrix
open scoped ComplexConjugate
lemma AT {a b c:Type} [Fintype a] [Fintype b] [Fintype c]
    [DecidableEq a] [DecidableEq b] [DecidableEq c]
    (X:Op (a×b)) (D E:Matrix c a ℂ):
    Zbr
      (Zam D (1:Op b)*X*(Zam E (1:Op b))ᴴ)=
      D*Zbr X*Eᴴ:=by
  ext i j
  simp only [Zbr,ZdR,Zav,Zam,
    ZbL,Zbc,Zbx,ZaH,
    apply_ite,ite_mul,one_mul,mul_one,zero_mul,mul_ite,mul_zero,Finset.sum_ite_irrel,Zbh,
    ZdD,Zcg,Zat,if_true,Zct,ZaM,
    star_one,star_zero]
  rw [ZbX]
  apply Zaj rfl
  intro x _
  rw [ZbX]
lemma yw {a b c e:Type}
    [Fintype a] [Fintype b] [Fintype c] [Fintype e]
    [DecidableEq a] [DecidableEq b] [DecidableEq c] [DecidableEq e]
    (X:Op (a×b)) (D:Matrix c a ℂ) (W:Matrix e b ℂ) (hW:Wᴴ*W=1):
    Zbr (Zam D W*X*(Zam D W)ᴴ)=
      D*Zbr X*Dᴴ:=by
  have hf:Zam D W=
      Zam D (1:Op e)*Zam (1:Op a) W:=by
    simp only [Zam,← Zds,ZaO,ZaF]
  rw [hf,ZaN]
  calc
    _=Zbr
      (Zam D (1:Op e)*
       (Zam (1:Op a) W*X*(Zam (1:Op a) W)ᴴ)*
       (Zam D (1:Op e))ᴴ):=by simp only [Zad]
    _=_:=by rw [AT,zc _ W hW]
end
section
open Matrix
open scoped ComplexConjugate
lemma HT {A B C D:Type} (e:A ↪ C) (f:B ↪ D):
    aa (ZeN e f)=Zam (aa e) (aa f):=by
  ext ⟨c,d⟩ ⟨a,b⟩
  simp only [aa,Zam,ZbL]
  simp only [ZeN,Zas,Prod.map_apply,ZbM]
  by_cases h:c=e a <;> by_cases k:d=f b <;> simp [h,k]
lemma xc {A B C:Type} [Fintype B] (e:A ↪ B) (f:B ↪ C):
    aa (e.trans f)=aa f*aa e:=by
  ext c a
  simp only [Zav,aa,Zbz,mul_ite,mul_one,mul_zero]
  rw [Zbw (e a)]
  · simp
  · intro b hb hne
    simp only [if_neg hne]
  · simp
lemma GJ {L Q E:Type} [Fintype L] [DecidableEq L]
    [Fintype Q] [Fintype E] [DecidableEq Q] [DecidableEq E]
    (A B:L → Type) [∀ l,Fintype (A l)] [∀ l,Fintype (B l)]
    [∀ l,DecidableEq (A l)] [∀ l,DecidableEq (B l)]
    (q:(Σ l,A l) ↪ Q) (e:(Σ l,B l) ↪ E) (Z:Op (Σ l,A l×B l)):
    Zbr
      (aa (rZ A B q e)*Z*(aa (rZ A B q e))ᴴ)=
      aa q*d4 A B Z*(aa q)ᴴ:=by
  rw [rZ,xc,HT,ZaN]
  calc
    _=Zbr
      (Zam (aa q) (aa e)*
       (aa (ik A B)*Z*(aa (ik A B))ᴴ)*
       (Zam (aa q) (aa e))ᴴ):=by simp only [Zad]
    _=_:=by rw [yw _ _ _ (a6 e),O5]
end
section
open Matrix
open scoped ComplexConjugate
lemma FE {L B:Type} [DecidableEq L] [DecidableEq B]
    (d:L → ℕ) (A:L → Type) (label:(l:L) → A l → B)
    (V:(l:L) → Matrix (Fin (d l)) (A l) ℂ):
    Zai (@jt L B d) (ZaB _)
      (dE d A label V)=
      Zbq (fun l=> Zam (1:Op (Fin (d l)))
        (cy (label l) ((V l).map (starRingEnd ℂ)))):=by
  ext ⟨l,i,b,j⟩ ⟨k,q,a⟩
  change (if b=label k a then bP d A V ⟨l,(i,j)⟩ ⟨k,(q,a)⟩ else 0)=_
  by_cases hl:l=k
  · subst k
    simp only [bP,ZcK,Zam,
      ZbL,Zbc,cy,Zem,starRingEnd_apply]
    by_cases hi:i=q <;> by_cases hb:b=label l a <;> simp [hi,hb]
  · simp only [bP,Zdt _ _ _ hl,ite_self]
lemma FD {L B:Type} [DecidableEq B]
    (d:L → ℕ) (A:L → Type) [∀ l,Fintype (A l)] [∀ l,DecidableEq (A l)] [Fintype B]
    (label:(l:L) → A l → B) (V:(l:L) → Matrix (Fin (d l)) (A l) ℂ)
    (hV:∀ l a b,label l a=label l b → ((V l)ᴴ*V l) a b=if a=b then 1 else 0) (l:L):
    (cy (label l) ((V l).map (starRingEnd ℂ)))ᴴ*
      cy (label l) ((V l).map (starRingEnd ℂ))=1:=by
  apply Bs
  intro a b he
  rw [Pq]
  simp only [Zem,starRingEnd_apply,hV l a b he,apply_ite,star_one,star_zero]
  split_ifs <;> rfl
end
section
open Matrix
open scoped ComplexConjugate
lemma HL {A R S:Type} [Fintype A] [Fintype R] [Fintype S]
    (e:R ≃ S) (J:Matrix R A ℂ) (Y:Op A):
    Zai e e (J*Y*Jᴴ)=
      Zai e (ZaB _) J*Y*(Zai e (ZaB _) J)ᴴ:=by
  symm
  rw [ZbK]
  change (Zai e (ZaB _) J*Zai (ZaB _) (ZaB _) Y)*
    Zai (ZaB _) e Jᴴ=_
  rw [el,el]
lemma Ce {L B:Type} [Fintype L] [DecidableEq L] [Fintype B] [DecidableEq B]
    (d:L → ℕ) (A:L → Type) [∀ l,Fintype (A l)] [∀ l,DecidableEq (A l)]
    (label:(l:L) → A l → B) (V:(l:L) → Matrix (Fin (d l)) (A l) ℂ)
    (hV:∀ l a b,label l a=label l b → ((V l)ᴴ*V l) a b=if a=b then 1 else 0)
    (Y:Op (n1 d A)):
    d4 (fun l=> Fin (d l)) (fun l=> B×Fin (d l))
      (Zai (@jt L B d) (@jt L B d)
        (dE d A label V*Y*(dE d A label V)ᴴ))=
      d4 (fun l=> Fin (d l)) A Y:=by
  rw [HL,FE]
  exact Gs _ _ _
    (fun l=> cy (label l) ((V l).map (starRingEnd ℂ)))
    (FD d A label V hV) Y
end
section
open Matrix
open scoped ComplexConjugate
lemma wZ {a b:ℕ} (e:Fin b ↪ Fin a) (Z:Op (Bits a)):
    discard (aL e) Z=
      Zbr (Zai (aU e) (aU e) Z):=by
  ext x y
  exact xl (aL e) Z x y
lemma xf {A R S A':Type}
    [Fintype A] [Fintype R] [Fintype S] [Fintype A']
    (e:R ≃ S) (f:A ≃ A') (J:Matrix R A ℂ) (Y:Op A):
    Zai e e (J*Y*Jᴴ)=
      Zai e f J*Zai f f Y*(Zai e f J)ᴴ:=by
  symm
  rw [ZbK,el,el]
lemma wordCosetFourierEmbedding_regroup (n r d q:ℕ) (hq:n ≤ 2^q):
    Zai (aU (b2 n r q))
      (@jt (Shape n) (bJ n r d) (@spechtDim n))
      (aa (b_ n r d q hq))=
    aa (rZ (fun l:Shape n=> Fin (spechtDim l))
      (fun l=> bJ n r d×Fin (spechtDim l))
      (c1 n q hq) (wordCosetEnvironmentEmbedding n r d q hq)):=by
  rw [reindex_inclusion]
  congr 1
  apply ZbT
  rintro ⟨l,Q,beta,R⟩
  exact Ox beta.val.val (bg l Q) (bg l R)
lemma Sv (n r d q:ℕ) (hq:n ≤ 2^q)
    (Y:Op (bJ n r d×ds (@spechtDim n))):
    discard (aL (b2 n r q))
      (aa (b_ n r d q hq)*Y*
        (aa (b_ n r d q hq))ᴴ)=
      aa (c1 n q hq)*
        d4 (fun l:Shape n=> Fin (spechtDim l))
          (fun l=> bJ n r d×Fin (spechtDim l))
          (Zai (@jt (Shape n) (bJ n r d) (@spechtDim n))
            (@jt (Shape n) (bJ n r d) (@spechtDim n)) Y)*
        (aa (c1 n q hq))ᴴ:=by
  rw [wZ,xf
    (aU (b2 n r q))
    (@jt (Shape n) (bJ n r d) (@spechtDim n)),
    wordCosetFourierEmbedding_regroup,GJ]
lemma LW {n r d q:ℕ} (hfit:d ≤ 2^r) (hq:n ≤ 2^q)
    (Y:Op (gY n d)):
    discard (aL (b2 n r q))
      ((aa (b_ n r d q hq)*bm n r d hfit)*Y*
        (aa (b_ n r d q hq)*bm n r d hfit)ᴴ)=
      aa (c1 n q hq)*
        d4 (fun l:Shape n=> Fin (spechtDim l))
          (fun l=> aB l.val d) Y*
        (aa (c1 n q hq))ᴴ:=by
  have H:=Sv n r d q hq
    (bm n r d hfit*Y*(bm n r d hfit)ᴴ)
  have ht:=Ce (@spechtDim n)
    (fun l=> aB l.val d)
    (fun l p=> dx hfit l p.1 p.2) (fun l=> e6 l d)
    (fun l a b he=> shapeStripMatrix_gram hfit l a b he) Y
  change d4 _ _
    (Zai _ _ (bm n r d hfit*Y*(bm n r d hfit)ᴴ))=_ at ht
  rw [ht] at H
  simpa only [ZaN,Zad] using H
end
section
open Matrix
open scoped ComplexConjugate
lemma QE {A:Type} [Fintype A] [DecidableEq A] {w b:ℕ}
    (e:A ↪ Bits w) (output:Fin b ↪ Fin w) (word:Bits b)
    (he:∀ a i,e a (output i)=word i) (X:Op A):
    discard (aL output) (aa e*X*(aa e)ᴴ)=
      fun z z'=> if z=word ∧ z'=word then X.trace else 0:=by
  let C:=aL output
  let D:=discard C (aa e*X*(aa e)ᴴ)
  have hs (z:Bits b) (env:Environment C → Bool):
      (fun i=> ((dZ C).symm (z,env)) (C.output i))=z:=by
    exact congrArg (fun p:Bits b×(Environment C → Bool)=> p.1)
      ((dZ C).apply_symm_apply (z,env))
  have hr (z:Bits b) (env:Environment C → Bool) (hz:z≠word):
      ∀ a,aa e ((dZ C).symm (z,env)) a=0:=by
    intro a
    apply if_neg
    intro h
    apply hz
    funext i
    calc
      z i=((dZ C).symm (z,env)) (C.output i):=(congrFun (hs z env) i).symm
      _=word i:=by rw [h];exact he a i
  have acZ (z z':Bits b) (h:z≠word ∨ z'≠word):D z z'=0:=by
    change discard C _ z z'=0
    rw [xl]
    apply ZcW
    intro env _
    rcases h with h|h
    · simp only [Zav,hr z env h,zero_mul,Zbh]
    · simp only [Zav,ZaH,hr z' env h,star_zero,mul_zero,Zbh]
  have ht:D.trace=X.trace:=by
    change (discard C _).trace=X.trace
    rw [Ym]
    change (aa e*X*(aa e)ᴴ).trace=X.trace
    rw [Zdg,a6,ZaF]
  have hd:D word word=X.trace:=by
    have H:D.trace=D word word:=by
      change (∑ z,D z z)=D word word
      apply Zbw word
      · intro z _ hz
        exact acZ z z (Or.inl hz)
      · simp
    exact H.symm.trans ht
  ext z z'
  change D z z'=_
  by_cases hz:z=word
  · by_cases hz':z'=word
    · subst z;subst z';simpa only [eq_self,and_self,ite_true] using hd
    · rw [if_neg (fun h=> hz' h.2)]
      exact acZ z z' (Or.inr hz')
  · rw [if_neg (fun h=> hz h.1)]
    exact acZ z z' (Or.inl hz)
end
section
open Matrix
open scoped ComplexConjugate
lemma yg {A B:Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (U:Op B) (e:A ↪ B) (M:Matrix B A ℂ)
    (h:∀ a,U*ᵥbasisColumn (e a)=M*ᵥbasisColumn a):U*aa e=M:=by
  rw [wG]
  ext y a
  have H:=congrFun (h a) y
  simpa only [matrix_mulVec_basisColumn,ZaY,id_eq] using H
lemma CT {n k r:ℕ} (hn:0 < n)
    (hq:n ≤ 2^(qubits n+1)) (choices:aE n×Fin r → Bool)
    (l:Shape n) (wY:k < height l):
    (bf n k r hn:Op (Bits (ai n r)))*
      aa (d8 hq choices l)=
      aa ((ck hq l).trans
        (tC choices (diagramHookGrid n l.val)
          (je choices (diagramHookGrid n l.val)))):=by
  apply yg
  intro Q
  rw [inclusionMatrix_mulVec_basisColumn]
  change (bf n k r hn:Op (Bits (ai n r)))*ᵥ
    ak (nZ choices false (fun _=> false) (fun _=> false)
      (bb (qubits n+1) (bg l Q)))=_
  rw [dataSpechtStageEmbedding_apply]
  exact Ed hn hq choices l wY Q
lemma Di {n k r:ℕ} (hn:0 < n)
    (hq:n ≤ 2^(qubits n+1)) (choices:aE n×Fin r → Bool)
    (l:Shape n) (wY:k < height l) (X:Op (Fin (spechtDim l))):
    discard (aL (e8 n r))
      (((bf n k r hn:Op (Bits (ai n r)))*
        aa (d8 hq choices l))*X*
        ((bf n k r hn:Op (Bits (ai n r)))*
          aa (d8 hq choices l))ᴴ)=
      fun z z'=> if z=(fun j=> choices (.inr (finProdFinEquiv.symm j).1,(finProdFinEquiv.symm j).2)) ∧
        z'=(fun j=> choices (.inr (finProdFinEquiv.symm j).1,(finProdFinEquiv.symm j).2)) then X.trace else 0:=by
  rw [CT hn hq choices l wY]
  apply QE
  intro Q j
  exact Wv choices _ _ _ j
end
section
open Matrix
open scoped ComplexConjugate
lemma Gd {v w:ℕ} (output:Fin v ↪ Fin w)
    (env:aS output → Bool) (X:Op (Bits v)):
    discard (aL output)
      (aa (aJ output env)*X*(aa (aJ output env))ᴴ)=X:=by
  rw [wZ]
  ext z z'
  change (∑ e:aS output → Bool,
    (aa (aJ output env)*X*(aa (aJ output env))ᴴ)
      ((aU output).symm (z,e)) ((aU output).symm (z',e)))=X z z'
  rw [Zbw env]
  · exact y0 (aJ output env) X z z'
  · intro e _ hne
    have hr (a:Bits v):aa (aJ output env) ((aU output).symm (z,e)) a=0:=by
      apply if_neg
      intro he
      have H:=congrArg (fun y:Bits w=> (aU output y).2) he
      rw [Zbu,aR] at H
      exact hne H
    simp only [Zav,hr,zero_mul,Zbh]
  · simp
lemma GY {A:Type} [Fintype A] [DecidableEq A] {v w:ℕ}
    (output:Fin v ↪ Fin w) (env:aS output → Bool) (e:A ↪ Bits v) (X:Op A):
    discard (aL output)
      (aa (e.trans (aJ output env))*X*(aa (e.trans (aJ output env)))ᴴ)=
      aa e*X*(aa e)ᴴ:=by
  rw [← inclusion_mul_inclusion,ZaN]
  have H:=Gd output env (aa e*X*(aa e)ᴴ)
  simpa only [Zad] using H
end
section
open Matrix
open scoped ComplexConjugate
lemma x3 {u v w:ℕ} {e:Fin u ↪ Fin v} {f:Fin v ↪ Fin w}
    {E:Bits u ↪ Bits v} {F:Bits v ↪ Bits w}
    (hE:dT e E) (hF:dT f F):
    dT (e.trans f) (E.trans F):=by
  constructor
  · intro x
    funext i
    exact (congrFun (hF.1 (E x)) (e i)).trans (congrFun (hE.1 x) i)
  · intro x y
    funext j
    by_cases hj:∃ i,f i=j.val
    · obtain ⟨i,hi⟩:=hj
      have hin:∀ a,e a≠i:=by
        intro a ha
        exact j.property a ((congrArg f ha).trans hi)
      change F (E x) j.val=F (E y) j.val
      rw [← hi,congrFun (hF.1 (E x)) i,congrFun (hF.1 (E y)) i]
      exact congrFun (hE.2 x y) ⟨i,hin⟩
    · have hno:∀ i,f i≠j.val:=by simpa only [not_exists] using hj
      exact congrFun (hF.2 (E x) (E y)) ⟨j.val,hno⟩
lemma xv {v w:ℕ} {e:Fin v ↪ Fin w} {E:Bits v ↪ Bits w}
    (hE:dT e E):
    E=aJ e (fun j=> E (fun _=> false) j.val):=by
  apply ZbT
  intro x
  apply (aU e).injective
  rw [aR]
  exact ZaA (hE.1 x) (hE.2 x (fun _=> false))
lemma Ml {v w:ℕ} {e:Fin v ↪ Fin w} {E:Bits v ↪ Bits w}
    (hE:dT e E) (X:Op (Bits v)):
    discard (aL e) (aa E*X*(aa E)ᴴ)=X:=by
  rw [xv hE]
  exact Gd _ _ X
lemma BB {A:Type} [Fintype A] {v w:ℕ}
    {e:Fin v ↪ Fin w} {E:Bits v ↪ Bits w} (hE:dT e E)
    (M:Matrix (Bits v) A ℂ) (X:Op A):
    discard (aL e)
      ((aa E*M)*X*(aa E*M)ᴴ)=M*X*Mᴴ:=by
  have H:=Ml hE (M*X*Mᴴ)
  simpa only [ZaN,Zad] using H
end
section
open Matrix
lemma AH (n r q:ℕ):
    dT (nh n r q) (lb n r q):=by
  constructor
  · intro x;funext i;exact wordCosetBits_raw _ _ _ _ _ _ i
  · intro x y;funext j
    obtain ⟨w,hw⟩:=(Zaf (o9 n r q)).surjective j.val
    rw [← hw]
    cases w with
    | inl i=> exact (j.property i hw).elim
    | inr w=>
      simp only [lb,Zas,bw,
        finiteWireEncoding_apply,Zah,fy,ZaP]
lemma Gy {n r:ℕ} (shared:Bits (dq n))
    (base:Fin n → Bits (n*n)) (H:Fin n → Bits ((qubits n+1)+(qubits n+1))):
    dT (c0 n r) (k8 shared base H):=
  ⟨fun x=> sm x shared base H,
    fun x y=> schurOutputCosetPack_environment x y shared base H⟩
lemma M0 {I J K:Type} [Fintype I] [Fintype J] [Fintype K]
    (ctrl:I → Bool) (rest:K → Bool):
    dT (eQ I J K) (ia ctrl rest):=
  ⟨tS ctrl rest,Dc ctrl rest⟩
lemma QG {n r:ℕ} (choices:aE n×Fin r → Bool) (valid:Bool):
    dT (oL n r) (fw choices valid):=by
  constructor
  · intro x;funext i
    change fw choices valid x
      (Zaf _ (pB ((Zaf (iI n r)).symm i)))=x i
    rw [xg,JG,Zbu]
  · intro x y;funext j
    obtain ⟨w,hw⟩:=(Zaf (eI n r)).surjective j.val
    rw [xg,xg,← hw,Av,Av]
    rcases w with c|(u|p)
    · rfl
    · rfl
    · exact (j.property (Zaf (iI n r) p) (by
        simpa only [oL,Zas,Zah,pB] using hw)).elim
lemma dataPreparedRawEmbedding_prepared {n r:ℕ} (choices:aE n×Fin r → Bool)
    (ctrl:HookContent.SlotFrameInput n r → Bool) (shared:Bits (dq n))
    (base:Fin n → Bits (n*n)) (H:Fin n → Bits ((qubits n+1)+(qubits n+1))):
    dT (e8 n r) (dataPreparedRawEmbedding choices ctrl shared base H):=by
  have hp:=x3
    (x3
      (x3 (AH n r (qubits n+1))
        (Gy shared base H))
      (M0 ctrl (fun i:PEmpty=> nomatch i)))
    (QG choices true)
  have hw:(((nh n r (qubits n+1)).trans (c0 n r)).trans
      (eQ (HookContent.SlotFrameInput n r) (cU n r) PEmpty)).trans
        (oL n r)=e8 n r:=by
    apply ZbT
    intro j
    simp only [Zbz,nh,Zas,
      sH,eQ,oL,Zah,
      e8,ry,td]
  rw [hw] at hp
  exact hp
end
section
open Matrix
open scoped ComplexConjugate
lemma G0 {n k r:ℕ} (choices:aE n×Fin r → Bool)
    (l:Shape n) (p:aB l.val k):
    dT (e8 n r) (nx choices l p):=
  dataPreparedRawEmbedding_prepared choices _ _ _ _
lemma Jl {n k r:ℕ} (choices:aE n×Fin r → Bool)
    (l:Shape n) (p:aB l.val k):
    aa (nx choices l p)*
      aa (Zgi (fun x:Bits (n*r)=> ∀ i:Fin n,BooleanPrograms.binaryValue (cu x i) < k))=
    aa (fw choices true)*
      (aa (ia (J:=cU n r)
        (HookContent.tableauSortInput (B:=n) r (bz l.val k p)) (fun i:PEmpty=> nomatch i))*
        (aa (f9 (r:=r) l p)*
          aa (dy n r k (qubits n+1)))):=by
  have he:(Zgi (fun x:Bits (n*r)=> ∀ i:Fin n,BooleanPrograms.binaryValue (cu x i) < k)).trans
      (nx choices l p)=
      (((dy n r k (qubits n+1)).trans (f9 (r:=r) l p)).trans
        (ia (J:=cU n r)
          (HookContent.tableauSortInput (B:=n) r (bz l.val k p)) (fun i:PEmpty=> nomatch i))).trans
            (fw choices true):=rfl
  have H:=congrArg (fun e:gC n r k ↪ Bits (ai n r)=> aa e) he
  simpa only [xc,Zad] using H
lemma Ck {n k r:ℕ} (hn:0 < n) (hk:1 ≤ k)
    (hfit:k ≤ 2^r) (hq:n ≤ 2^(qubits n+1))
    (choices:aE n×Fin r → Bool) (l:Shape n) (wY:height l ≤ k)
    (p:aB l.val k)
    (Zv:je choices (diagramHookGrid n l.val)=
      HookContent.tableauGridCode (B:=n) r (bz l.val k p)):
    (bf n k r hn:Op (Bits (ai n r)))*
      aa (d8 hq choices l)=
      aa (nx choices l p)*
        (aa (Zgi (fun x:Bits (n*r)=>
          ∀ i:Fin n,BooleanPrograms.binaryValue (cu x i) < k))*
          (bd n r k hfit*aa (mF l p))):=by
  apply yg
  intro Q
  have H:=Dh hn hk hfit hq choices l wY Q p Zv
  have hM:=congrArg (fun M:Matrix (Bits (ai n r)) (gC n r k) ℂ=>
    M*bd n r k hfit) (Jl choices l p)
  simp only [Zad] at hM
  have htotal:=congrArg (fun M:Matrix (Bits (ai n r)) (gY n k) ℂ=>
    M*aa (mF l p)) hM
  rw [← Zad _ (bd n r k hfit)
    (aa (mF l p)),← Zad,htotal]
  rw [← Zap,inclusionMatrix_mulVec_basisColumn]
  change _*ᵥbasisColumn (nZ choices false (fun _=> false) (fun _=> false)
    (bb (qubits n+1) (bg l Q)))=_
  rw [dataSpechtStageEmbedding_apply]
  exact H
end
section
open Matrix
open scoped ComplexConjugate
lemma implementationDataUnitary_valid_channel {n k r:ℕ} (hn:0 < n) (hk:1 ≤ k)
    (hfit:k ≤ 2^r) (hq:n ≤ 2^(qubits n+1))
    (choices:aE n×Fin r → Bool) (l:Shape n) (wY:height l ≤ k)
    (p:aB l.val k)
    (Zv:je choices (diagramHookGrid n l.val)=
      HookContent.tableauGridCode (B:=n) r (bz l.val k p))
    (X:Op (Fin (spechtDim l))):
    discard (aL (e8 n r))
      (((bf n k r hn:Op (Bits (ai n r)))*
        aa (d8 hq choices l))*X*
        ((bf n k r hn:Op (Bits (ai n r)))*
          aa (d8 hq choices l))ᴴ)=
      cP hfit l p*X*(cP hfit l p)ᴴ:=by
  rw [Ck hn hk hfit hq choices l wY p Zv]
  exact BB (G0 choices l p)
    (cP hfit l p) X
lemma zI {n k r:ℕ} (hn:0 < n) (hk:1 ≤ k)
    (hfit:k+n < 2^r) (hq:n ≤ 2^(qubits n+1))
    (x:a4 n k) (l:Shape n) (wY:height l ≤ k)
    (X:Op (Fin (spechtDim l))):
    discard (aL (e8 n r))
      (((bf n k r hn:Op (Bits (ai n r)))*
        aa (d8 hq (cq r x) l))*X*
        ((bf n k r hn:Op (Bits (ai n r)))*
          aa (d8 hq (cq r x) l))ᴴ)=
      cP (by omega:k ≤ 2^r) l (fi l wY x)*X*
        (cP (by omega:k ≤ 2^r) l (fi l wY x))ᴴ:=
  implementationDataUnitary_valid_channel hn hk (by omega) hq _ l wY _
    (I2 hk hfit l wY x) X
end
section
open Matrix
lemma xA {b c:ℕ} (e:Fin c ↪ Fin b) (X:Op (Bits b)):
    circuitChannel (j7 e) X=discard (aL e) X:=by
  have hE:inputEmbedding (j7 e)=(1:Op (Bits b)):=nn []
  unfold circuitChannel
  rw [hE]
  change discard (aL e) (((1:Op (Bits b))*1)*X*((1:Op (Bits b))*1)ᴴ)=_
  simp only [ZaF,ZaO,Zdj]
  congr 1
  exact ZaO X
end
section
open Matrix
open scoped ComplexConjugate ENNReal
lemma GQ {A B:Type} [Fintype A] [Fintype B]
    [DecidableEq A] (e:A ↪ B):
    Zbl (f4 (aa e)):=by
  refine ⟨sandwichLinearMap_CP _,?_⟩
  intro X
  change (aa e*X*(aa e)ᴴ).trace=X.trace
  rw [Zdg,a6,ZaF]
lemma Ji {A:Type} [Fintype A] [Nonempty A]
    [DecidableEq A] {w b:ℕ} (input:A ↪ Bits w) (output:Fin b ↪ Fin w)
    (U V:Zab (Bits w) ℂ) (accuracy:ℕ)
    (Lr:∀ x y,‖(V:Op (Bits w)) x y-(U:Op (Bits w)) x y‖ ≤
      ((2:ℝ)^(accuracy+10*w+1))⁻¹):
    diamond (fun X:Op A=>
      discard (aL output)
        (((V:Op (Bits w))*aa input)*X*((V:Op (Bits w))*aa input)ᴴ)-
      discard (aL output)
        (((U:Op (Bits w))*aa input)*X*((U:Op (Bits w))*aa input)ᴴ)) ≤
      ZaX (((2:ℝ)^accuracy)⁻¹):=by
  let T:=f4 (V:Op (Bits w))-f4 (U:Op (Bits w))
  let S:=f4 (aa input)
  let D:=p8 (j7 output)
  have hD:=yA (j7 output)
  have hS:=GQ input
  have adq:diamond T ≤ ZaX (((2:ℝ)^(accuracy+4*w))⁻¹):=by
    have hT:(T:Op (Bits w) → Op (Bits w))=
        fun X=> (V:Op (Bits w))*X*(V:Op (Bits w))ᴴ-(U:Op (Bits w))*X*(U:Op (Bits w))ᴴ:=by
      funext X
      rfl
    rw [hT]
    have H:=Pr V U (((2:ℝ)^(accuracy+10*w+1))⁻¹) (by positivity) Lr
    have he:accuracy+10*w+1=(accuracy+4*w)+6*w+1:=by omega
    simpa only [Zdp,Zan,ZeH,ZdH,Zed,
      he,JN] using H
  have hpre:=Jj T (by positivity) adq S hS
  have hpost:=C8 D hD (T.comp S)
  have abE:(fun X:Op A=>
      discard (aL output)
        (((V:Op (Bits w))*aa input)*X*((V:Op (Bits w))*aa input)ᴴ)-
      discard (aL output)
        (((U:Op (Bits w))*aa input)*X*((U:Op (Bits w))*aa input)ᴴ))=
      fun X=> D ((T.comp S) X):=by
    funext X
    have Zy (Y:Op (Bits w)):D Y=discard (aL output) Y:=by
      rw [xN,xA]
    change _=D
      ((V:Op (Bits w))*(aa input*X*(aa input)ᴴ)*(V:Op (Bits w))ᴴ-
       (U:Op (Bits w))*(aa input*X*(aa input)ᴴ)*(U:Op (Bits w))ᴴ)
    rw [map_sub,Zy,Zy]
    simp only [ZaN,Zad]
  rw [abE]
  refine (hpost.trans hpre).trans (ZcP ?_)
  have hc:(Zaa A:ℝ) ≤ (2:ℝ)^w:=by
    have H:=ZfG input input.injective
    exact_mod_cast (show Zaa A ≤ 2^w by simpa using H)
  simp only [Zdp,Zan,ZeH,ZdH,Zed]
  calc
    _ ≤ ((2:ℝ)^w)^2*((2:ℝ)^w)^2*((2:ℝ)^(accuracy+4*w))⁻¹:=by gcongr
    _=((2:ℝ)^accuracy)⁻¹:=by
      rw [pow_add,show 4*w=w*4 by omega,pow_mul]
      field_simp
      <;> ring
end
section
open Matrix
open scoped ComplexConjugate
lemma quantumChannel_comp {A B D:Type} [Fintype A] [Fintype B] [Fintype D]
    (F:Op B →ₗ[ℂ] Op D) (G:Op A →ₗ[ℂ] Op B)
    (hF:Zbl F) (hG:Zbl G):
    Zbl (F.comp G):=by
  constructor
  · intro r X hX
    exact hF.1 r _ (hG.1 r X hX)
  · intro X
    exact (hF.2 (G X)).trans (hG.2 X)
lemma zw {A B:Type} [Fintype A] [Fintype B] [DecidableEq A]
    (M:Matrix B A ℂ) (hM:Mᴴ*M=1):
    Zbl (f4 M):=by
  refine ⟨sandwichLinearMap_CP M,?_⟩
  intro X
  change (M*X*Mᴴ).trace=X.trace
  rw [Zdg,hM,ZaF]
lemma Kl {n k r:ℕ} (hn:0 < n)
    (choices:aE n×Fin r → Bool) (X:Op (Bits (n*((qubits n+1)+(qubits n+1))))):
    bQ (k:=k) hn choices X=
      discard (aL (e8 n r))
        (((bf n k r hn:Op (Bits (ai n r)))*
          aa (bI choices))*X*
          ((bf n k r hn:Op (Bits (ai n r)))*
            aa (bI choices))ᴴ):=by
  let M:Matrix (Bits (ai n r)) (Bits (n*((qubits n+1)+(qubits n+1)))) ℂ:=
    (bf n k r hn:Op (Bits (ai n r)))*aa (bI choices)
  exact (xN (j7 (e8 n r)) (M*X*Mᴴ)).trans
    (xA (e8 n r) (M*X*Mᴴ))
lemma Bt {n k r:ℕ} (hn:0 < n)
    (choices:aE n×Fin r → Bool):
    Zbl (bQ (k:=k) hn choices):=by
  apply quantumChannel_comp
  · exact yA _
  · apply zw
    have hu:(bf n k r hn:Op (Bits (ai n r)))ᴴ*
        (bf n k r hn:Op (Bits (ai n r)))=1:=
      (bf n k r hn).property.1
    rw [ZaN,Zad,← Zad
      (bf n k r hn:Op (Bits (ai n r)))ᴴ,
      hu,ZaF,a6]
lemma Aq {n k r:ℕ} (hn:0 < n)
    (hq:n ≤ 2^(qubits n+1)) (choices:aE n×Fin r → Bool)
    (l:Shape n) (X:Op (Fin (spechtDim l))):
    bQ (k:=k) hn choices
      (aa (ck hq l)*X*(aa (ck hq l))ᴴ)=
    discard (aL (e8 n r))
      (((bf n k r hn:Op (Bits (ai n r)))*
        aa (d8 hq choices l))*X*
        ((bf n k r hn:Op (Bits (ai n r)))*
          aa (d8 hq choices l))ᴴ):=by
  rw [Kl]
  have he:d8 hq choices l=
      (ck hq l).trans (bI choices):=rfl
  rw [he,xc]
  congr 1
  simp only [ZaN,Zad]
end
section
open Matrix
open scoped ComplexConjugate
lemma KN {A B:Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (U:Zab B ℂ) (e:A ↪ B):
    ((U:Op B)*aa e)ᴴ*((U:Op B)*aa e)=1:=by
  have hu:(U:Op B)ᴴ*(U:Op B)=1:=U.property.1
  rw [ZaN,Zad,← Zad (U:Op B)ᴴ,hu,
    ZaF,a6]
lemma wM {A:Type} [Fintype A] {w b:ℕ}
    (U:Zab (Bits w) ℂ) (input:A ↪ Bits w) (output:Fin b ↪ Fin w) (X:Op A):
    e9 U input output X=
      discard (aL output) (((U:Op (Bits w))*aa input)*X*((U:Op (Bits w))*aa input)ᴴ):=by
  let M:Matrix (Bits w) A ℂ:=(U:Op (Bits w))*aa input
  exact (xN (j7 output) (M*X*Mᴴ)).trans (xA output (M*X*Mᴴ))
lemma unitaryBasisChannel_isQuantumChannel {A:Type} [Fintype A] [DecidableEq A] {w b:ℕ}
    (U:Zab (Bits w) ℂ) (input:A ↪ Bits w) (output:Fin b ↪ Fin w):
    Zbl (e9 U input output):=
  quantumChannel_comp _ _ (yA _) (zw _ (KN U input))
end
section
lemma K2 {v w₀ w₁:ℕ} (e₀:Fin v ↪ Fin w₀) (e₁:Fin v ↪ Fin w₁)
    (x:Bits (mw e₀ e₁)) (i:Fin w₁):
    (tU e₀ e₁ x).1 i=x (cj e₀ e₁ i):=rfl
lemma sharedInputSelection_not_output_private {v w₀ w₁:ℕ} (e₀:Fin v ↪ Fin w₀) (e₁:Fin v ↪ Fin w₁)
    (j:aS e₁) (i:Fin w₀):
    bU e₀ e₁ i≠cj e₀ e₁ j.val:=by
  obtain ⟨z,rfl⟩:=(h5 e₀).surjective i
  cases z with
  | inl k=>
    rw [F3,CD]
    intro h
    exact j.property k ((cj e₀ e₁).injective h)
  | inr k=>
    rw [F1,yN]
    intro h
    have H:=(Zaf (oU e₀ e₁)).injective h
    exact Sum.inr_ne_inl H
lemma Fv {v w₀ w₁:ℕ} (e₀:Fin v ↪ Fin w₀) (e₁:Fin v ↪ Fin w₁)
    (x:Bits w₀):
    tU e₀ e₁ (aJ (bU e₀ e₁) (fun _=> false) x)=
      (aJ e₁ (fun _=> false) (fun i=> x (e₀ i)),fun j:aS e₀=> x j.val):=by
  apply ZaA
  · funext i
    rw [K2]
    change aJ (bU e₀ e₁) (fun _=> false) x (cj e₀ e₁ i)=
      aJ e₁ (fun _=> false) (fun i=> x (e₀ i)) i
    by_cases hi:∃ j,e₁ j=i
    · obtain ⟨j,rfl⟩:=hi
      rw [← CD,xS,xS]
    · have ac2:∀ j,e₁ j≠i:=by simpa only [not_exists] using hi
      let j:aS e₁:=⟨i,ac2⟩
      let hg:aS (bU e₀ e₁):=
        ⟨cj e₀ e₁ i,fun k=> sharedInputSelection_not_output_private e₀ e₁ j k⟩
      exact (zD (bU e₀ e₁) (fun _=> false) x hg).trans
        (zD e₁ (fun _=> false) (fun i=> x (e₀ i)) j).symm
  · funext j
    change aJ (bU e₀ e₁) (fun _=> false) x
      (Zaf _ (.inr j:oU e₀ e₁))=x j.val
    rw [← yN,xS]
end
section
lemma Me {v w₀ w₁:ℕ} (e₀:Fin v ↪ Fin w₀) (e₁:Fin v ↪ Fin w₁) (x:Bits w₀):
    (fun z:aS (cj e₀ e₁)=> aJ (bU e₀ e₁) (fun _=> false) x z.val)=
      iu e₀ e₁ (fun j:aS e₀=> x j.val):=by
  funext z
  obtain ⟨w,hw⟩:=(Zaf (oU e₀ e₁)).surjective z.val
  cases w with
  | inl i=> exact (z.property i hw).elim
  | inr j=>
    simp only [iu,Zas]
    rw [← hw]
    simp only [Zah,ZaP]
    rw [← yN,xS]
lemma TY {v w₀ w₁:ℕ} (e₀:Fin v ↪ Fin w₀) (e₁:Fin v ↪ Fin w₁) (x:Bits w₀):
    aU (cj e₀ e₁) (aJ (bU e₀ e₁) (fun _=> false) x)=
      (aJ e₁ (fun _=> false) ((aU e₀ x).1),
        iu e₀ e₁ ((aU e₀ x).2)):=by
  apply ZaA
  · have H:=congrArg (fun z:Bits w₁×(aS e₀ → Bool)=> z.1)
      (Fv e₀ e₁ x)
    exact H
  · exact Me e₀ e₁ x
end
section
open Matrix
open scoped ComplexConjugate
lemma SM {v w₀ w₁:ℕ} (e₀:Fin v ↪ Fin w₀) (e₁:Fin v ↪ Fin w₁):
    Zai (aU (cj e₀ e₁)) (aU e₀)
      (aa (aJ (bU e₀ e₁) (fun _=> false)))=
      Zam (aa (aJ e₁ (fun _=> false)))
        (aa (iu e₀ e₁)):=by
  rw [reindex_inclusion,← HT]
  congr 1
  apply ZbT
  intro z
  change aU (cj e₀ e₁)
    (aJ (bU e₀ e₁) (fun _=> false) ((aU e₀).symm z))=
      (aJ e₁ (fun _=> false) z.1,iu e₀ e₁ z.2)
  have H:=TY e₀ e₁ ((aU e₀).symm z)
  simpa only [Zbu] using H
lemma NB {v w₀ w₁:ℕ} (e₀:Fin v ↪ Fin w₀) (e₁:Fin v ↪ Fin w₁)
    (X:Op (Bits w₀)):
    discard (aL (cj e₀ e₁))
      (aa (aJ (bU e₀ e₁) (fun _=> false))*X*
        (aa (aJ (bU e₀ e₁) (fun _=> false)))ᴴ)=
      aa (aJ e₁ (fun _=> false))*discard (aL e₀) X*
        (aa (aJ e₁ (fun _=> false)))ᴴ:=by
  rw [wZ,xf
    (aU (cj e₀ e₁)) (aU e₀),SM]
  rw [yw _ _ _ (a6 (iu e₀ e₁))]
  rw [← wZ e₀]
end
section
open Matrix
open scoped ComplexConjugate
lemma Tw {v w:ℕ} (e:Fin v ↪ Fin w) (U:Op (Bits v)) (X:Op (Bits w)):
    discard (aL e) (aP e U*X*(aP e U)ᴴ)=
      U*discard (aL e) X*Uᴴ:=by
  rw [wZ,xf (aU e) (aU e)]
  have hU:Zai (aU e) (aU e) (aP e U)=
      Zam U (1:Op (aS e → Bool)):=by
    ext x y
    simp only [aP,ZbZ,ZaY,Zfm,Zbu]
  rw [hU,AT,← wZ e]
end
section
open Matrix
lemma selectCircuitOutput_split_symm {a b c:ℕ} (C:Circuit a b) (e:Fin c ↪ Fin b)
    (z:Bits c) (env:Environment (iD C e) → Bool):
    (dZ (iD C e)).symm (z,env)=
      (dZ C).symm ((aU e).symm (z,(kM C e env).1),
        (kM C e env).2):=by
  let s:=kM C e env
  let u:=(aU e).symm (z,s.1)
  let v:=(dZ C).symm (u,s.2)
  have hu:=(aU e).apply_symm_apply (z,s.1)
  have hv:=(dZ C).apply_symm_apply (u,s.2)
  have acM:(fun i=>u (e i))=z:=congrArg ZaU hu
  have acO:(fun i:aS e=>u i.val)=s.1:=congrArg Zbb hu
  have abX:(fun i=>v (C.output i))=u:=congrArg ZaU hv
  have acL:(fun i:Environment C=>v i.val)=s.2:=congrArg Zbb hv
  apply (dZ (iD C e)).injective
  rw [Zbu]
  symm
  apply ZaA
  · funext i
    change v (C.output (e i))=z i
    rw [congrFun abX (e i),congrFun acM i]
  · funext w
    obtain ⟨t,rfl⟩:=(outputEnvironmentIndexEquiv C e).surjective w
    cases t with
    | inl j=>
      change v (C.output j.val)=env (tk C e (.inl j))
      rw [congrFun abX j.val,congrFun acO j]
      rfl
    | inr j=>
      change v j.val=env (tk C e (.inr j))
      rw [congrFun acL j]
      rfl
lemma discard_selectCircuitOutput {a b c:ℕ} (C:Circuit a b) (e:Fin c ↪ Fin b)
    (Y:Op (Bits C.wires)):
    discard (iD C e) Y=discard (aL e) (discard C Y):=by
  ext z z'
  rw [xl]
  have he:=(kM C e).symm.sum_comp (fun env=>
    Y ((dZ (iD C e)).symm (z,env))
      ((dZ (iD C e)).symm (z',env)))
  rw [← he,Zbx]
  rw [xl]
  apply Zaj rfl
  intro l hl
  calc
    _=(∑ o:Environment C → Bool,Y ((dZ C).symm ((aU e).symm (z,l),o))
        ((dZ C).symm ((aU e).symm (z',l),o))):=by
      apply Zaj rfl
      intro o ho
      rw [selectCircuitOutput_split_symm C e z ((kM C e).symm (l,o)),
        selectCircuitOutput_split_symm C e z' ((kM C e).symm (l,o))]
      simp only [Zbu]
    _=_:=(xl C Y ((aU e).symm (z,l)) ((aU e).symm (z',l))).symm
lemma G8 {a b c:ℕ} (C:Circuit a b) (e:Fin c ↪ Fin b)
    (X:Op (Bits a)):
    circuitChannel (iD C e) X=discard (aL e) (circuitChannel C X):=by
  unfold circuitChannel
  exact discard_selectCircuitOutput C e _
end
section
lemma zl {a b c:ℕ} (e:Fin a ↪ Fin b) (f:Fin b ↪ Fin c)
    (X:Op (Bits c)):
    discard (aL (e.trans f)) X=
      discard (aL e) (discard (aL f) X):=
  discard_selectCircuitOutput (aL f) e X
end
section
open Matrix
open scoped ComplexConjugate
lemma IK {A:Type} [Fintype A] [DecidableEq A] {q w₀ w₁ b:ℕ}
    (e₀:Fin q ↪ Fin w₀) (e₁:Fin q ↪ Fin w₁)
    (U₀:Zab (Bits w₀) ℂ) (U₁:Zab (Bits w₁) ℂ)
    (input:A ↪ Bits w₀) (output:Fin b ↪ Fin w₁) (X:Op A):
    e9 (qB e₀ e₁ U₀ U₁)
      (input.trans (aJ (bU e₀ e₁) (fun _=> false)))
      (output.trans (cj e₀ e₁)) X=
    e9 U₁ (aJ e₁ (fun _=> false)) output
      (e9 U₀ input e₀ X):=by
  let EI:Matrix (Bits (mw e₀ e₁)) (Bits w₀) ℂ:=
    aa (aJ (bU e₀ e₁) (fun _=> false))
  let M:Matrix (Bits w₀) A ℂ:=(U₀:Op (Bits w₀))*aa input
  let L:Op (Bits (mw e₀ e₁)):=aP (cj e₀ e₁) (U₁:Op (Bits w₁))
  have hi:(qB e₀ e₁ U₀ U₁:Op (Bits (mw e₀ e₁)))*
      aa (input.trans (aJ (bU e₀ e₁) (fun _=> false)))=L*(EI*M):=by
    rw [qB,ZbA,xc]
    change (L*aP (bU e₀ e₁) (U₀:Op (Bits w₀)))*
      (EI*aa input)=_
    rw [Zad,← Zad (aP (bU e₀ e₁) (U₀:Op (Bits w₀))),
      liftWireMatrix_attach_intertwines]
    simp only [Zad]
    rfl
  rw [wM,hi,zl]
  have hm:(L*(EI*M))*X*(L*(EI*M))ᴴ=L*(EI*(M*X*Mᴴ)*EIᴴ)*Lᴴ:=by
    simp only [ZaN,Zad]
  have hd:discard (aL (cj e₀ e₁)) ((L*(EI*M))*X*(L*(EI*M))ᴴ)=
      (U₁:Op (Bits w₁))*discard (aL (cj e₀ e₁))
        (EI*(M*X*Mᴴ)*EIᴴ)*(U₁:Op (Bits w₁))ᴴ:=by
    rw [hm]
    exact Tw _ _ _
  refine (congrArg (fun Z:Op (Bits w₁)=> discard (aL output) Z) hd).trans ?_
  have hs:=NB e₀ e₁ (M*X*Mᴴ)
  have hs':discard (aL (cj e₀ e₁)) (EI*(M*X*Mᴴ)*EIᴴ)=
      aa (aJ e₁ (fun _=> false))*(e9 U₀ input e₀ X)*
        (aa (aJ e₁ (fun _=> false)))ᴴ:=by
    rw [wM]
    exact hs
  refine (congrArg (fun Z:Op (Bits w₁)=> discard (aL output)
    ((U₁:Op (Bits w₁))*Z*(U₁:Op (Bits w₁))ᴴ)) hs').trans ?_
  have hr:=wM U₁ (aJ e₁ (fun _=> false)) output (e9 U₀ input e₀ X)
  refine Eq.trans ?_ hr.symm
  congr 1
  simp only [ZaN,Zad]
end
section
open Matrix
open scoped ComplexConjugate
lemma LV {n r d:ℕ} (hn:0 < n) (hd:1 ≤ d)
    (hfit:d ≤ 2^r) (hq:n ≤ 2^(qubits n+1)) (X:Op (gC n r d)):
    discard (aL (b2 n r (qubits n+1)))
      (((cY n r hn:Op (Bits (aD n r (qubits n+1))))*
        aa (dy n r d (qubits n+1)))*X*
        ((cY n r hn:Op (Bits (aD n r (qubits n+1))))*
          aa (dy n r d (qubits n+1)))ᴴ)=
      aa (c1 n (qubits n+1) hq)*
        d4 (fun l:Shape n=> Fin (spechtDim l))
          (fun l=> aB l.val d)
          ((bd n r d hfit)ᴴ*X*bd n r d hfit)*
        (aa (c1 n (qubits n+1) hq))ᴴ:=by
  rw [Be hn hd hfit hq]
  have H:=LW hfit hq
    ((bd n r d hfit)ᴴ*X*bd n r d hfit)
  simpa only [ZaN,Zce,Zad] using H
end
section
open Matrix
open scoped ComplexConjugate
lemma LD {A B C D:Type} [Fintype B]
    (e:A ≃ B) (f:C ≃ D) (M:Matrix A C ℂ):
    (aa e.toEmbedding)ᴴ*Zai e f M=Zai (ZaB A) f M:=by
  ext a d
  simp only [Zav,ZaH,aa,ZbB,
    apply_ite,star_one,star_zero,ite_mul,one_mul,zero_mul]
  change (∑ b:B,if b=e a then M (e.symm b) (f.symm d) else 0)=M a (f.symm d)
  rw [Zbw (e a)]
  · simp only [eq_self,ite_true,Zah]
  · intro b _ hne;exact if_neg hne
  · simp
lemma Vi {A B:Type} (e:A ≃ B):
    (aa e.toEmbedding)ᴴ=aa e.symm.toEmbedding:=by
  ext a b
  simp only [ZaH,aa,ZbB,apply_ite,star_one,star_zero]
  by_cases h:b=e a
  · have h':a=e.symm b:=by rw [h,Zah]
    simp only [if_pos h,if_pos h']
  · have h':a≠e.symm b:=by intro he;apply h;exact (e.symm_apply_eq.mp he.symm)
    simp only [if_neg h,if_neg h']
lemma NM {A B C D W:Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (acz:A ≃ B) (acD:C ≃ D) (acF:A ↪ W) (M:Matrix A C ℂ):
    aa (acz.symm.toEmbedding.trans acF)*Zai acz acD M*
      aa acD.toEmbedding=aa acF*M:=by
  have hh:(aa acz.toEmbedding)ᴴ*Zai acz acD M*
      aa acD.toEmbedding=M:=by
    rw [LD,wG]
    ext a c
    simp only [ZaY,id_eq,ZbZ,ZfH,ZdU,
      ZbB,Zah]
  have H:=congrArg (fun Z:Matrix A C ℂ=> aa acF*Z) hh
  simpa only [xc,← Vi,Zad] using H
end
section
open Matrix
open scoped ComplexConjugate
lemma equivInclusion_sandwich {A B:Type} [Fintype A] [Fintype B]
    (e:A ≃ B) (X:Op A):
    aa e.toEmbedding*X*(aa e.toEmbedding)ᴴ=Zai e e X:=by
  ext u v
  obtain ⟨a,rfl⟩:=e.surjective u
  obtain ⟨b,rfl⟩:=e.surjective v
  exact (y0 e.toEmbedding X a b).trans (by
    simp only [ZbZ,ZaY,Zah])
lemma Pp {Q A B:Type} [Fintype Q] [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (e:A ≃ B) (X:Op Q):
    aa (Zcm (ZaB Q) e).toEmbedding*
      Zam X ((Zaa A:ℂ)⁻¹ • (1:Op A))*
      (aa (Zcm (ZaB Q) e).toEmbedding)ᴴ=
      Zam X ((Zaa B:ℂ)⁻¹ • (1:Op B)):=by
  rw [equivInclusion_sandwich,ZcF e]
  ext ⟨q,b⟩ ⟨q',b'⟩
  simp only [ZbZ,ZaY,Equiv.prodCongr_symm,ZfH,
    Equiv.prodCongr_apply,Prod.map_apply,ZdU,Zam,ZbL,
    Zcf,Zbc,e.symm.injective.eq_iff]
end
section
open Matrix
open scoped ComplexConjugate
lemma A9 {n r d:ℕ} (hn:0 < n) (hfit:d ≤ 2^r):
    Zbl (f_ (d:=d) hn hfit):=
  unitaryBasisChannel_isQuantumChannel _ _ _
lemma I3 {n r d:ℕ} (hn:0 < n) (hd:1 ≤ d)
    (hfit:d ≤ 2^r) (hq:n ≤ 2^(qubits n+1)) (X:Op (Word n d)):
    f_ hn hfit X=
      aa (c1 n (qubits n+1) hq)*
        d4 (fun l:Shape n=> Fin (spechtDim l))
          (fun l=> aB l.val d)
          ((bd n r d hfit)ᴴ*
            Zai (bs n r d hfit) (bs n r d hfit) X*
            bd n r d hfit)*
        (aa (c1 n (qubits n+1) hq))ᴴ:=by
  let U:Op (Bits (aD n r (qubits n+1))):=cY n r hn
  let R:Matrix (Bits (aD n r (qubits n+1))) (gC n r d) ℂ:=
    aa (dy n r d (qubits n+1))
  let XB:Op (gC n r d):=
    Zai (bs n r d hfit) (bs n r d hfit) X
  have hXB:aa (bs n r d hfit).toEmbedding*X*
      (aa (bs n r d hfit).toEmbedding)ᴴ=XB:=
    equivInclusion_sandwich _ X
  have hi:(U*aa (iS n r d hfit))*X*
      (U*aa (iS n r d hfit))ᴴ=(U*R)*XB*(U*R)ᴴ:=by
    rw [iS,xc,← hXB]
    simp only [ZaN,Zad]
    rfl
  have H:=LV hn hd hfit hq XB
  change discard (aL (b2 n r (qubits n+1))) ((U*R)*XB*(U*R)ᴴ)=_ at H
  exact (wM (cY n r hn)
    (iS n r d hfit) (b2 n r (qubits n+1)) X).trans
      ((congrArg (fun Z:Op (Bits (aD n r (qubits n+1)))=>
        discard (aL (b2 n r (qubits n+1))) Z) hi).trans H)
end
section
namespace HookContent
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma Mi {I:Type} [Fintype I] {m:I → ℕ} (hm:∀ i,0 < m i)
    (t q:ℕ) (hq:∀ i,ch (m i) ≤ q) (seed:Bits (ng m t)) (i:I):
    (fun j=> px m t q seed (i,j))=au q (n9 hm t seed i).val:=by
  funext j
  rw [← k1 (fun k=> px m t q seed (i,k)) j,
    rejectionBitWords_value hm t q hq]
  rfl
end HookContent
end
section
open Matrix
open scoped ENNReal
open BooleanPrograms
lemma HW {n k r:ℕ} (hk:1 ≤ k) (accuracy:ℕ)
    (yJ:∀ i,ch (b5 n k i) ≤ r)
    (seed:Bits (aF n k accuracy)) (i:aE n):
    (fun j=> dD n k r accuracy seed (i,j))=
      au r (pg hk accuracy seed i).val:=
  HookContent.Mi (h8 hk)
    (nG n accuracy) r yJ seed i
lemma Ll {A B:Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    {n k:ℕ} (hk:1 ≤ k) (accuracy:ℕ)
    (F:a4 n k → Op A →ₗ[ℂ] Op B)
    (hF:∀ x,Zbl (F x)):
    diamond (fun X:Op A=> br
      (fun seed:Bits (ng (b5 n k)
        (gW (Zaa (aE n)) accuracy))=>
        F (n9 (h8 hk)
          (gW (Zaa (aE n)) accuracy) seed)) X-
      br F X) ≤ ZaX (((2:ℝ)^accuracy)⁻¹):=
  diamond_rejection_bit_samples (I:=aE n) (a:=A) (b:=B)
    (m:=b5 n k) (h8 hk) accuracy F hF
lemma implementationTrials_bound (n accuracy:ℕ):nG n accuracy ≤ accuracy+n*n+n+2:=by
  have hc:ZcS 2 (n*n+n+1) ≤ n*n+n+1:=
    ZfY (ZaJ Zdk)
  unfold nG gW
  rw [implementationChoice_card]
  omega
lemma implementationSeedWidth_bound {n k r:ℕ} (accuracy:ℕ)
    (yJ:∀ i,ch (b5 n k i) ≤ r):
    aF n k accuracy ≤ (n*n+n)*(accuracy+n*n+n+2)*r:=by
  have H:=SR (b5 n k) r (nG n accuracy) yJ
  rw [implementationChoice_card] at H
  exact H.trans (ZcB r (ZbD _ (implementationTrials_bound n accuracy)))
end
section
open Matrix
open BooleanPrograms
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma dataSeedDecoderPermutation_source {n k r:ℕ} (accuracy:ℕ)
    (Q:Bits (n*((qubits n+1)+(qubits n+1)))) (seed:Bits (aF n k accuracy)):
    pX n k r accuracy
      (Zao (bI (fun _:aE n×Fin r=> false) Q) seed)=
      Zao (bI (dD n k r accuracy seed) Q) seed:=by
  have hr:(fun i=> (Zao
      (bI (fun _:aE n×Fin r=> false) Q) seed:Bits (aw n k r accuracy))
        (fZ (ai n r) (aF n k accuracy) i))=seed:=by
    funext i
    change Zao _ seed (i.natAdd (ai n r))=seed i
    simp only [ZaT]
  change bO _ _ _ _=_
  unfold bO
  rw [hr]
  have hi (choices:aE n×Fin r → Bool):bI choices Q=
      dW choices false (fun _=> false) (fun _=> false) (bk (r:=r) Q):=
    dataSpechtStageEmbedding_apply choices false (fun _=> false) (fun _=> false) Q
  simp_rw [hi]
  funext i
  refine Zao (fun j=> ?_) (fun j=> ?_) i
  · simp only [uJ,ZaS]
    obtain ⟨w,rfl⟩:=(Zaf (eI n r)).surjective j
    simp only [Zah]
    rcases w with p|(u|p)
    · rcases p with ⟨c,b⟩
      change ZaG
        (dW (fun _:aE n×Fin r=> false) false (fun _=> false) (fun _=> false)
          (bk (r:=r) Q) (Zaf _ (u3 (c,b)))) _=
        dW (dD n k r accuracy seed) false (fun _=> false) (fun _=> false)
          (bk (r:=r) Q) (Zaf _ (u3 (c,b)))
      rw [xQ,xQ]
      simp only [iq,u3,Zbt,ZbO,t8,
        Zah]
    · change dW _ _ _ _ _ (Zaf _ (.inr (.inl u)))=
        dW _ _ _ _ _ (Zaf _ (.inr (.inl u)))
      rw [xQ,xQ]
      rfl
    · change dW _ _ _ _ _ (Zaf _ (.inr (.inr p)))=
        dW _ _ _ _ _ (Zaf _ (.inr (.inr p)))
      rw [xQ,xQ]
      rfl
  · simp only [uJ,ZaT]
end
section
open Matrix
end
section
open scoped ComplexConjugate
lemma OD (q:ℕ):
    (((Zac 2/2:ℝ):ℂ)^q)*star ((((Zac 2/2:ℝ):ℂ)^q))=
      (Zaa (Bits q):ℂ)⁻¹:=by
  have hr:(Zac 2/2)^2=(2:ℝ)⁻¹:=by nlinarith [ZbS (by norm_num:(0:ℝ) ≤ 2)]
  have hc:(((Zac 2/2:ℝ):ℂ))*(((Zac 2/2:ℝ):ℂ))=(2:ℂ)⁻¹:=by
    have hh:=congrArg (fun x:ℝ=>(x:ℂ)) hr
    simpa only [Complex.ofReal_pow,pow_two,ZcZ,Complex.ofReal_inv,Complex.ofReal_ofNat] using hh
  simp only [Bits,Zdp,Zan,ZeH,ZdH,Zed,
    Zcs,map_pow,Zdi,← mul_pow,hc,inv_pow]
end
section
open Matrix
open scoped ComplexConjugate
lemma Py {S X Y:Type} [Fintype S] [Fintype X]
    (alpha:ℂ) (ha:alpha*star alpha=(Zaa S:ℂ)⁻¹) (M:S → Matrix Y X ℂ)
    (X₀:Op X) (s:S) (y y':Y):
    (j9 alpha M*X₀*(j9 alpha M)ᴴ) (s,y) (s,y')=
      (Zaa S:ℂ)⁻¹*(M s*X₀*(M s)ᴴ) y y':=by
  rw [← ha]
  simp only [j9,Zav,ZaH,star_mul,ZaM,Zct]
  apply Zaj rfl
  intro j _
  apply Zaj rfl
  intro i _
  ring
lemma PV {S X Y:Type} [Fintype S] [Fintype X]
    (alpha:ℂ) (ha:alpha*star alpha=(Zaa S:ℂ)⁻¹) (M:S → Matrix Y X ℂ) (X₀:Op X):
    tq (j9 alpha M*X₀*(j9 alpha M)ᴴ)=
      (Zaa S:ℂ)⁻¹ • ∑ s:S,M s*X₀*(M s)ᴴ:=by
  ext y y'
  simp only [tq,Py alpha ha,Zcf,ZbJ,smul_eq_mul,
    ZaM]
end
section
open Matrix
open scoped ComplexConjugate
lemma PU (v q:ℕ) (x:Bits v):
    n5 v q*ᵥbasisColumn x=
      ∑ seed:Bits q,(((Zac 2/2:ℝ):ℂ)^q) • ak (Zao x seed):=by
  rw [matrix_mulVec_basisColumn]
  funext y
  obtain ⟨⟨z,s⟩,rfl⟩:=(cn v q).symm.surjective y
  rw [Rf]
  have hp:(fun i:Fin v=> (cn v q).symm (z,s) (i.castAdd q))=z:=by
    funext i
    change Zao z s (i.castAdd q)=z i
    simp only [ZaS]
  rw [hp]
  have he (t:Bits q):(cn v q).symm (z,s)=Zao x t ↔ z=x ∧ s=t:=by
    change (cn v q).symm (z,s)=(cn v q).symm (x,t) ↔ _
    rw [(cn v q).symm.injective.eq_iff,ZbM]
  simp only [Zcn,Zco,smul_eq_mul,ak,he]
  by_cases h:z=x <;> simp [h,eq_comm]
end
section
open Matrix
open scoped ComplexConjugate
lemma G_ {v q:ℕ} (seed:Bits q):
    dT (prefixEmbedding v q) (fJ seed):=by
  constructor
  · intro x;funext i
    change Zao x seed (i.castAdd q)=x i
    simp only [ZaS]
  · intro x y;funext j
    have hj:v ≤ j.val.val:=by
      by_contra h
      have hlt:j.val.val < v:=Nat.lt_of_not_ge h
      exact j.property ⟨j.val.val,hlt⟩ (Zak rfl)
    let k:Fin q:=⟨j.val.val-v,by have H:=j.val.isLt;omega⟩
    have he:j.val=k.natAdd v:=Zak (by dsimp [k];omega)
    rw [he]
    change (Zao x seed:Bits (v+q)) (k.natAdd v)=(Zao y seed:Bits (v+q)) (k.natAdd v)
    simp only [ZaT]
lemma Kc {v q:ℕ} (seed:Bits q) (U:Op (Bits v)):
    aP (prefixEmbedding v q) U*aa (fJ seed)=
      aa (fJ seed)*U:=by
  rw [xv (G_ seed)]
  exact liftWireMatrix_attach_intertwines _ _ _
lemma R9 {S A B:Type} [Fintype A] (s t:S) (M:Matrix A B ℂ) (a:A) (b:B):
    (aa (nq (A:=A) s)*M) (t,a) b=if t=s then M a b else 0:=by
  simp only [Zav,aa,nq,Zas,
    ZbM,ite_mul,one_mul,zero_mul]
  by_cases h:t=s <;> simp [h]
lemma Vq {S A B:Type} [Fintype S] [Fintype A] (alpha:ℂ) (M:S → Matrix A B ℂ):
    j9 alpha M=
      ∑ s:S,alpha • (aa (nq (A:=A) s)*M s):=by
  ext ⟨s,a⟩ b
  simp only [j9,ZbJ,Zcf,smul_eq_mul,R9,
    mul_ite,mul_zero]
  simp
lemma Hy {v q:ℕ} (seed:Bits q):
    Zai (j8 v q) (ZaB (Bits v))
      (aa (fJ seed))=
      aa (nq (A:=Bits v) seed):=by
  rw [reindex_inclusion]
  congr 1
  apply ZbT
  intro x
  change j8 v q (Zao x seed)=(seed,x)
  apply ZaA <;> funext i <;>
    simp only [j8,Zbi,Equiv.prodComm_apply,Prod.swap,cn,
      ZaQ,ZaS,ZaT]
end
section
open Matrix
open scoped ComplexConjugate
lemma GR {n k r:ℕ} (hn:0 < n) (a:ℕ):
    (cC n k r a hn:Op (Bits (aw n k r a)))*
      aa (fH n k r a)=
      ∑ seed:Bits (aF n k a),(((Zac 2/2:ℝ):ℂ)^(aF n k a)) •
        (aa (fJ seed)*fR n k r a hn seed):=by
  apply yg
  intro Q
  let x:=bI (fun _:aE n×Fin r=> false) Q
  have hH:aP (fZ (ai n r) (aF n k a))
      (gp (aF n k a):Op (Bits (aF n k a)))*ᵥ
      ak (aZ (ai n r) (aw n k r a) (ZdM _ _) x)=
      n5 (ai n r) (aF n k a)*ᵥbasisColumn x:=by
    rw [n5,← Zap,inclusionMatrix_mulVec_basisColumn]
  have hL (seed:Bits (aF n k a)):
      aP (prefixEmbedding (ai n r) (aF n k a))
        (bf n k r hn:Op (Bits (ai n r)))*ᵥ
        ak (Zao (bI (dD n k r a seed) Q) seed)=
      (aa (fJ seed)*fR n k r a hn seed)*ᵥbasisColumn Q:=by
    let U:Op (Bits (ai n r)):=bf n k r hn
    let E:Matrix (Bits (aw n k r a)) (Bits (ai n r)) ℂ:=
      aa (fJ seed)
    let J:Matrix (Bits (ai n r)) (Bits (n*((qubits n+1)+(qubits n+1)))) ℂ:=
      aa (bI (dD n k r a seed))
    let L:Op (Bits (aw n k r a)):=
      aP (prefixEmbedding (ai n r) (aF n k a)) U
    have hi:L*E=E*U:=Kc seed U
    calc
      _=(L*E)*ᵥbasisColumn (bI (dD n k r a seed) Q):=by
        rw [← Zap,inclusionMatrix_mulVec_basisColumn]
        rfl
      _=(E*U)*ᵥbasisColumn (bI (dD n k r a seed) Q):=
        congrArg (fun M:Matrix (Bits (aw n k r a)) (Bits (ai n r)) ℂ=>
          M*ᵥbasisColumn (bI (dD n k r a seed) Q)) hi
      _=(E*(U*J))*ᵥbasisColumn Q:=by
        simp only [← Zap,J,inclusionMatrix_mulVec_basisColumn]
      _=_:=rfl
  change ((aP (prefixEmbedding (ai n r) (aF n k a))
      (bf n k r hn:Op (Bits (ai n r))))*
    ((ah (pX n k r a):Op (Bits (aw n k r a)))*
      (aP (fZ (ai n r) (aF n k a))
        (gp (aF n k a):Op (Bits (aF n k a)))*1)))*ᵥ
      ak (aZ (ai n r) (aw n k r a) (ZdM _ _) x)=_
  rw [ZaO]
  conv_lhs=> simp only [← Zap]
  rw [hH,PU]
  simp only [Zbs,Zba,de,x,
    dataSeedDecoderPermutation_source,hL,Matrix.sum_mulVec,Matrix.smul_mulVec]
end
section
lemma BX {n r:ℕ}:
    bI (fun _:aE n×Fin r=> false)=
      aJ (mx n r) (fun _=> false):=by
  apply ZbT
  intro Q
  apply (aU (mx n r)).injective
  rw [aR]
  apply ZaA
  · change (fun i=> bI (fun _:aE n×Fin r=> false) Q
        (Zaf _ (pW i)))=Q
    rw [bI,dataSpechtStageEmbedding_apply]
    exact Ge (r:=r) (fun _=> false) false (fun _=> false) (fun _=> false) Q
  · funext j
    obtain ⟨w,hw⟩:=(Zaf (eI n r)).surjective j.val
    change bI (fun _:aE n×Fin r=> false) Q j.val=false
    rw [bI,dataSpechtStageEmbedding_apply,← hw,xQ]
    rcases w with c|(u|((c|c)|(o|p)))
    all_goals try rfl
    change bk (r:=r) Q (Zaf _ o)=false
    let jo:aS (g3 n r):=⟨Zaf _ o,by
      intro i he
      have hwQ:=(Zaf (cU n r)).injective
        ((xO i).symm.trans he)
      apply j.property i
      change Zaf _ (pW i)=j.val
      rw [← hw]
      change Zaf _ (td (.inl (hZ i)))=
        Zaf _ (td o)
      rw [hwQ]⟩
    exact congrFun (zq (r:=r) Q) jo
    all_goals exact PEmpty.elim p
lemma Lk {n k r a:ℕ}:
    fH n k r a=
      aJ (fW n k r a) (fun _=> false):=by
  apply ZbT
  intro Q
  apply (aU (fW n k r a)).injective
  rw [aR]
  apply ZaA
  · funext i
    change aZ (ai n r) (aw n k r a) (ZdM _ _)
      (bI (fun _:aE n×Fin r=> false) Q)
        ((mx n r i).castAdd (aF n k a))=Q i
    simp only [aZ,Zas,Zei,dif_pos (mx n r i).isLt]
    rw [BX]
    exact xS _ _ Q i
  · funext j
    by_cases hj:j.val.val < ai n r
    · let i:Fin (ai n r):=⟨j.val.val,hj⟩
      have hi:∀ x,mx n r x≠i:=by
        intro x hx
        apply j.property x
        apply Zak
        change (mx n r x).val=j.val.val
        exact congrArg ZaV hx
      change aZ (ai n r) (aw n k r a) (ZdM _ _)
        (bI (fun _:aE n×Fin r=> false) Q) j.val=false
      simp only [aZ,Zas,dif_pos hj]
      rw [BX]
      exact zD _ _ Q ⟨i,hi⟩
    · change aZ (ai n r) (aw n k r a) (ZdM _ _)
        (bI (fun _:aE n×Fin r=> false) Q) j.val=false
      simp only [aZ,Zas,dif_neg hj]
end
section
open Matrix
lemma Wa (v q:ℕ) (z:Bits v)
    (env:Environment (aL (prefixEmbedding v q)) → Bool):
    (dZ (aL (prefixEmbedding v q))).symm (z,env)=
      Zao z (rh v q env):=by
  apply (dZ (aL (prefixEmbedding v q))).injective
  rw [Zbu]
  symm
  apply ZaA
  · funext i
    change Zao z _ (i.castAdd q)=z i
    simp only [ZaS]
  · funext j
    let k:Fin q:=rO v q j
    have hj:j.val=k.natAdd v:=by
      apply Zak
      have hge:=prefix_unselected_ge j
      change j.val.val=v+(j.val.val-v)
      omega
    change (Zao z (rh v q env):Bits (v+q)) j.val=env j
    rw [hj]
    simp only [ZaT]
    change env ((rO v q).symm ((rO v q) j))=env j
    rw [Zah]
lemma Yn (v q:ℕ) (X:Op (Bits (v+q))) (z z':Bits v):
    discard (aL (prefixEmbedding v q)) X z z'=
      ∑ s:Bits q,X (Zao z s) (Zao z' s):=by
  rw [xl]
  simp_rw [Wa]
  exact (rh v q).sum_comp (fun s=> X (Zao z s) (Zao z' s))
lemma Oe (v q:ℕ) (X:Op (Bits (v+q))):
    discard (aL (prefixEmbedding v q)) X=
      tq (Zai (j8 v q) (j8 v q) X):=by
  ext z z'
  rw [Yn]
  rfl
end
section
open Matrix
open scoped ComplexConjugate
lemma E0 {n k r:ℕ} (hn:0 < n) (a:ℕ):
    Zai (j8 (ai n r) (aF n k a))
      (ZaB (Bits (n*((qubits n+1)+(qubits n+1)))))
      ((cC n k r a hn:Op (Bits (aw n k r a)))*
        aa (fH n k r a))=
      j9 ((((Zac 2/2:ℝ):ℂ)^(aF n k a)))
        (fR n k r a hn):=by
  have hr (seed:Bits (aF n k a)):
      Zai (j8 (ai n r) (aF n k a))
        (ZaB (Bits (n*((qubits n+1)+(qubits n+1)))))
        (aa (fJ seed)*fR n k r a hn seed)=
      aa (nq (A:=Bits (ai n r)) seed)*
        fR n k r a hn seed:=by
    have H:=el (j8 (ai n r) (aF n k a))
      (ZaB (Bits (ai n r))) (ZaB (Bits (n*((qubits n+1)+(qubits n+1)))))
      (aa (fJ seed)) (fR n k r a hn seed)
    rw [Hy] at H
    exact H.symm
  rw [GR,Vq]
  ext z Q
  simp only [ZbZ,ZaY,ZbJ,Zcf]
  apply Zaj rfl
  intro seed _
  exact congrArg (fun M:Matrix (Bits (aF n k a)×Bits (ai n r))
      (Bits (n*((qubits n+1)+(qubits n+1)))) ℂ=>
    (((Zac 2/2:ℝ):ℂ)^(aF n k a)) • M z Q) (hr seed)
lemma Ci {n k r:ℕ} (hn:0 < n) (a:ℕ)
    (X:Op (Bits (n*((qubits n+1)+(qubits n+1))))):
    discard (aL (prefixEmbedding (ai n r) (aF n k a)))
      (((cC n k r a hn:Op (Bits (aw n k r a)))*
        aa (fH n k r a))*X*
        ((cC n k r a hn:Op (Bits (aw n k r a)))*
          aa (fH n k r a))ᴴ)=
      (Zaa (Bits (aF n k a)):ℂ)⁻¹ •
        (∑ seed:Bits (aF n k a),fR n k r a hn seed*X*
          (fR n k r a hn seed)ᴴ):=by
  rw [Oe,HL,E0]
  exact PV _ (OD _) _ X
lemma CQ {n k r:ℕ} (hn:0 < n) (a:ℕ)
    (X:Op (Bits (n*((qubits n+1)+(qubits n+1))))):
    discard (aL (fu n k r a))
      (((cC n k r a hn:Op (Bits (aw n k r a)))*
        aa (fH n k r a))*X*
        ((cC n k r a hn:Op (Bits (aw n k r a)))*
          aa (fH n k r a))ᴴ)=
      (Zaa (Bits (aF n k a)):ℂ)⁻¹ •
        (∑ seed:Bits (aF n k a),bQ (k:=k) hn
          (dD n k r a seed) X):=by
  rw [fu,zl]
  refine (congrArg (fun Z:Op (Bits (ai n r))=>
    discard (aL (e8 n r)) Z) (Ci hn a X)).trans ?_
  let D:=p8 (j7 (e8 n r))
  have hd (Y:Op (Bits (ai n r))):D Y=discard (aL (e8 n r)) Y:=
    (xN _ Y).trans (xA _ Y)
  rw [← hd,map_smul,map_sum]
  congr 1
end
section
open Matrix
open scoped ComplexConjugate
lemma Ie {A B:Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (b:B) (X:Op A) (i j:A×B):
    (aa (fh (A:=A) b)*X*(aa (fh (A:=A) b))ᴴ) i j=
      if i.2=b ∧ j.2=b then X i.1 j.1 else 0:=by
  rcases i with ⟨i,u⟩
  rcases j with ⟨j,v⟩
  simp only [Zav,ZaH,aa,fh,
    Zas,ZbM,apply_ite,star_one,star_zero,ite_mul,mul_ite,
    one_mul,zero_mul,mul_one,mul_zero]
  by_cases hu:u=b <;> by_cases hv:v=b <;> simp [hu,hv]
lemma Jc {A B:Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (X:Op A):
    (∑ b:B,aa (fh (A:=A) b)*X*(aa (fh (A:=A) b))ᴴ)=
      Zam X (1:Op B):=by
  ext ⟨i,u⟩ ⟨j,v⟩
  simp only [ZbJ,Ie,Zam,ZbL,
    Zbc]
  rw [Zbw u]
  · by_cases h:u=v <;> simp [h,eq_comm]
  · intro b _ hne
    exact if_neg (by intro h;exact hne h.1.symm)
  · simp
lemma Ba {A B:Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (X:Op A):
    (Zaa B:ℂ)⁻¹ •
      (∑ b:B,aa (fh (A:=A) b)*X*(aa (fh (A:=A) b))ᴴ)=
      Zam X ((Zaa B:ℂ)⁻¹ • (1:Op B)):=by
  rw [Jc]
  ext ⟨i,u⟩ ⟨j,v⟩
  simp only [Zam,ZbL,Zcf,smul_eq_mul]
  ring
end
section
open Matrix
open scoped ComplexConjugate
lemma CV {n k r:ℕ} (hn:0 < n) (hk:1 ≤ k)
    (hfit:k+n < 2^r) (hq:n ≤ 2^(qubits n+1)) (l:Shape n) (wY:height l ≤ k)
    (X:Op (Fin (spechtDim l))):
    (Zaa (a4 n k):ℂ)⁻¹ •
      (∑ x:a4 n k,bQ (k:=k) hn (cq r x)
        (aa (ck hq l)*X*(aa (ck hq l))ᴴ))=
    (Zaa (aB l.val k):ℂ)⁻¹ •
      (∑ p:aB l.val k,cP (by omega:k ≤ 2^r) l p*X*
        (cP (by omega:k ≤ 2^r) l p)ᴴ):=by
  have hx (x:a4 n k):
      bQ (k:=k) hn (cq r x)
        (aa (ck hq l)*X*(aa (ck hq l))ᴴ)=
      cP (by omega:k ≤ 2^r) l (fi l wY x)*X*
        (cP (by omega:k ≤ 2^r) l (fi l wY x))ᴴ:=
    (Aq hn hq _ l X).trans
      (zI hn hk hfit hq x l wY X)
  simp_rw [hx]
  ext y z
  simp only [Zcf,ZbJ,Zco,Zcn,smul_eq_mul]
  exact BG hn hk l wY (fun p=>
    (cP (by omega:k ≤ 2^r) l p*X*(cP (by omega:k ≤ 2^r) l p)ᴴ) y z)
lemma Dk {n k r:ℕ} (hn:0 < n) (hk:1 ≤ k)
    (hq:n ≤ 2^(qubits n+1)) (l:Shape n) (wY:k < height l)
    (X:Op (Fin (spechtDim l))):
    (Zaa (a4 n k):ℂ)⁻¹ •
      (∑ x:a4 n k,bQ (k:=k) hn (cq r x)
        (aa (ck hq l)*X*(aa (ck hq l))ᴴ))=
    (Zaa (Word n k):ℂ)⁻¹ •
      (∑ w:Word n k,fun z z'=> if z=c_ r w ∧ z'=c_ r w then X.trace else 0):=by
  have hx (x:a4 n k):
      bQ (k:=k) hn (cq r x)
        (aa (ck hq l)*X*(aa (ck hq l))ᴴ)=
      (fun z z'=> if z=c_ r ((jd n k x).2) ∧
        z'=c_ r ((jd n k x).2) then X.trace else 0):=
    (Aq hn hq _ l X).trans
      (Di hn hq _ l wY X)
  simp_rw [hx]
  ext y z
  simp only [Zcf,ZbJ,Zco,Zcn,smul_eq_mul]
  have H:=GV (n:=n) hk
    (fun w=> if y=c_ r w ∧ z=c_ r w then X.trace else 0)
  exact H
lemma OU {A B D:Type} [Fintype A] [Fintype B] [Fintype D]
    [DecidableEq A] [DecidableEq B] (M:Matrix D (A×B) ℂ) (X:Op A):
    (Zaa B:ℂ)⁻¹ •
      (∑ b:B,(M*aa (fh (A:=A) b))*X*
        (M*aa (fh (A:=A) b))ᴴ)=
      M*Zam X ((Zaa B:ℂ)⁻¹ • (1:Op B))*Mᴴ:=by
  have H:=congrArg (fun Z:Op (A×B)=> M*Z*Mᴴ) (Ba (B:=B) X)
  simpa only [ZdC,ZeC,ZdB,ZeL,ZcJ,
    ZaN,Zad] using H
end
section
open Matrix
open scoped ComplexConjugate
lemma IL {n k r:ℕ} (hfit:k ≤ 2^r) (l:Shape n)
    (X:Op (Fin (spechtDim l))):
    (Zaa (aB l.val k):ℂ)⁻¹ •
      (∑ p:aB l.val k,cP hfit l p*X*
        (cP hfit l p)ᴴ)=qC hfit l X:=by
  have he (p:aB l.val k):
      jX hfit l*aa (fh (A:=Fin (spechtDim l)) p)=
        cP hfit l p:=by
    unfold jX cP mF
    rw [xc]
    simp only [Zad]
    rfl
  have H:=OU (jX hfit l) X
  simp_rw [he] at H
  exact H
lemma TP {A B:Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (e:A ↪ B) (c:ℂ):
    (∑ a:A,fun z z'=> if z=e a ∧ z'=e a then c else 0)=
      aa e*(c • (1:Op A))*(aa e)ᴴ:=by
  ext z z'
  simp only [Zcn,ZdC,ZeC,ZaO,Zcf,
    smul_eq_mul,Zav,ZaH,aa,apply_ite,star_one,star_zero,
    ZaM]
  apply Zaj rfl
  intro a _
  by_cases hz:z=e a <;> by_cases hz':z'=e a <;> simp [hz,hz']
lemma z1 {n k r:ℕ} (hn:0 < n) (hk:1 ≤ k)
    (hfit:k+n < 2^r) (hq:n ≤ 2^(qubits n+1)) (l:Shape n) (wY:height l ≤ k)
    (X:Op (Fin (spechtDim l))):
    (Zaa (a4 n k):ℂ)⁻¹ •
      (∑ x:a4 n k,bQ (k:=k) hn (cq r x)
        (aa (ck hq l)*X*(aa (ck hq l))ᴴ))=
      qC (by omega:k ≤ 2^r) l X:=
  (CV hn hk hfit hq l wY X).trans
    (IL (by omega) l X)
lemma Ar {n k r:ℕ} (hn:0 < n) (hk:1 ≤ k)
    (hfit:k ≤ 2^r) (hq:n ≤ 2^(qubits n+1)) (l:Shape n) (wY:k < height l)
    (X:Op (Fin (spechtDim l))):
    (Zaa (a4 n k):ℂ)⁻¹ •
      (∑ x:a4 n k,bQ (k:=k) hn (cq r x)
        (aa (ck hq l)*X*(aa (ck hq l))ᴴ))=
      aa (bD (n:=n) r hfit)*((X.trace / (k^n:ℕ)) • (1:Op (Word n k)))*
        (aa (bD (n:=n) r hfit))ᴴ:=by
  rw [Dk hn hk hq l wY X]
  have H:=TP (bD (n:=n) r hfit) X.trace
  have H':=congrArg (fun Z:Op (Bits (n*r))=> (Zaa (Word n k):ℂ)⁻¹ • Z) H
  simp only [O1,Word,Zdp,Zan,ZdC,
    ZeC,smul_smul,div_eq_mul_inv,mul_comm] at H' ⊢
  convert H' using 1
  congr 1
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
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
end
section
open Matrix
open scoped ComplexConjugate
lemma Ah {n r d:ℕ} (hn:0 < n) (hd:1 ≤ d) (hfit:d ≤ 2^r):
    ∃ S:SchurTransform (p5 n) d,S.U=b7 n r d hfit:=by
  exact (concreteSchur_correctness hn hd hfit).1
end
section
open Matrix
open scoped ComplexConjugate
lemma Gt {n r k:ℕ} (hfit:k ≤ 2^r):
    aa (bD (n:=n) r hfit)*(b7 n r k hfit)ᴴ*
      aa (cM n k).toEmbedding=
      aa (tQ n r k)*bd n r k hfit:=by
  rw [b7,ZbK,Zce]
  exact NM (bs n r k hfit).symm
    (cM n k) (tQ n r k) (bd n r k hfit)
lemma Gv {n r k:ℕ} (hfit:k ≤ 2^r) (l:Shape n):
    (aa (bD (n:=n) r hfit)*(b7 n r k hfit)ᴴ*
      includeLabel (k:=k) l)*
      aa (Zcm (ZaB (Fin (spechtDim l))) (eR (d:=k) l)).toEmbedding=
      jX hfit l:=by
  have hc:aa (cM n k).toEmbedding*
      aa (df (fun l:Shape n=> Fin (spechtDim l)×aB l.val k) l)=
      includeLabel (k:=k) l*
        aa (Zcm (ZaB (Fin (spechtDim l))) (eR (d:=k) l)).toEmbedding:=by
    have hi:includeLabel (k:=k) l=aa (df
        (fun l:Shape n=> Fin (spechtDim l)×Fin (weylDim k l)) l):=by
      ext i j
      simp only [includeLabel,aa,df,Zas]
      split_ifs <;> rfl
    rw [hi]
    rw [inclusion_mul_inclusion,inclusion_mul_inclusion]
    rfl
  have H:=congrArg (fun M:Matrix (Bits (n*r)) (gY n k) ℂ=>
    M*aa (df (fun l:Shape n=> Fin (spechtDim l)×aB l.val k) l))
      (Gt hfit)
  simp only [Zad] at H
  rw [hc] at H
  simpa only [jX,Zad] using H
lemma Gw {n r k:ℕ} (hfit:k ≤ 2^r) (l:Shape n)
    (X:Op (Fin (spechtDim l))):
    qC hfit l X=
      (aa (bD (n:=n) r hfit)*(b7 n r k hfit)ᴴ*
        includeLabel (k:=k) l)*
        Zam X ((weylDim k l:ℂ)⁻¹ • (1:Op (Fin (weylDim k l))))*
        (aa (bD (n:=n) r hfit)*(b7 n r k hfit)ᴴ*
          includeLabel (k:=k) l)ᴴ:=by
  let M:Matrix (Bits (n*r)) (Fin (spechtDim l)×Fin (weylDim k l)) ℂ:=
    aa (bD (n:=n) r hfit)*(b7 n r k hfit)ᴴ*includeLabel (k:=k) l
  have H:=congrArg (fun Z:Op (Fin (spechtDim l)×Fin (weylDim k l))=> M*Z*Mᴴ)
    (Pp (eR (d:=k) l) X)
  have hs:=Gv hfit l
  change M*aa (Zcm (ZaB (Fin (spechtDim l))) (eR (d:=k) l)).toEmbedding=
    jX hfit l at hs
  have H':(M*aa (Zcm (ZaB (Fin (spechtDim l))) (eR (d:=k) l)).toEmbedding)*
      Zam X ((Zaa (aB l.val k):ℂ)⁻¹ •
        (1:Op (aB l.val k)))*
      (M*aa (Zcm (ZaB (Fin (spechtDim l))) (eR (d:=k) l)).toEmbedding)ᴴ=
      M*Zam X ((weylDim k l:ℂ)⁻¹ • (1:Op (Fin (weylDim k l))))*Mᴴ:=by
    simpa only [Zan,ZaN,Zad] using H
  rw [hs] at H'
  exact H'
end
section
open Matrix
open scoped ComplexConjugate
lemma M3 {L:Type} [Fintype L] [DecidableEq L]
    (A:L → Type) [∀ l,Fintype (A l)] [∀ l,DecidableEq (A l)] (X:(l:L) → Op (A l)):
    Zbq X=
      ∑ l:L,aa (df A l)*X l*(aa (df A l))ᴴ:=by
  have hc:(∑ l:L,aa (df A l)*(aa (df A l))ᴴ)=1:=
    partitionInclusion_complete (ZaB (Σ l,A l))
  calc
    _=Zbq X*(∑ l:L,aa (df A l)*(aa (df A l))ᴴ):=by rw [hc,ZaO]
    _=_:=by
      simp only [ZdB,← Zad,blockDiagonal'_fiber]
lemma linearMap_encoded_blockDiagonal {L B C:Type} [Fintype L] [DecidableEq L]
    [Fintype B] [Fintype C] (A:L → Type) [∀ l,Fintype (A l)] [∀ l,DecidableEq (A l)]
    (J:(Σ l,A l) ↪ B) (F:Op B →ₗ[ℂ] Op C) (X:(l:L) → Op (A l)):
    F (aa J*Zbq X*(aa J)ᴴ)=
      ∑ l:L,F (aa ((df A l).trans J)*X l*
        (aa ((df A l).trans J))ᴴ):=by
  rw [M3,ZdB,ZeL,map_sum]
  apply Zaj rfl
  intro l _
  congr 1
  rw [xc]
  simp only [ZaN,Zad]
end
section
open Matrix
open scoped ComplexConjugate
lemma CX {n k r:ℕ} (hn:0 < n) (hk:1 ≤ k)
    (hfit:k+n < 2^r) (hq:n ≤ 2^(qubits n+1)) (l:Shape n) (X:Op (Fin (spechtDim l))):
    (Zaa (a4 n k):ℂ)⁻¹ •
      (∑ x:a4 n k,bQ (k:=k) hn (cq r x)
        (aa (ck hq l)*X*(aa (ck hq l))ᴴ))=
      gv (by omega:k ≤ 2^r) l X:=by
  by_cases hh:k < height l
  · rw [gv,if_pos hh]
    exact Ar hn hk (by omega) hq l hh X
  · rw [gv,if_neg hh]
    exact z1 hn hk hfit hq l (ZdN hh) X
lemma CW {n k r d:ℕ} (hn:0 < n) (hk:1 ≤ k)
    (hfit:k+n < 2^r) (hq:n ≤ 2^(qubits n+1)) (Y:Op (gY n d)):
    (Zaa (a4 n k):ℂ)⁻¹ •
      (∑ x:a4 n k,bQ (k:=k) hn (cq r x)
        (aa (c1 n (qubits n+1) hq)*
          d4 (fun l:Shape n=> Fin (spechtDim l))
            (fun l=> aB l.val d) Y*
          (aa (c1 n (qubits n+1) hq))ᴴ))=
      ∑ l:Shape n,gv (by omega:k ≤ 2^r) l
        (Zbr (ix
          (fun l:Shape n=> Fin (spechtDim l)×aB l.val d) Y l)):=by
  have hx (x:a4 n k):
      bQ (k:=k) hn (cq r x)
        (aa (c1 n (qubits n+1) hq)*
          d4 (fun l:Shape n=> Fin (spechtDim l))
            (fun l=> aB l.val d) Y*
          (aa (c1 n (qubits n+1) hq))ᴴ)=
      ∑ l:Shape n,bQ (k:=k) hn (cq r x)
        (aa (ck hq l)*
          Zbr (ix
            (fun l:Shape n=> Fin (spechtDim l)×aB l.val d) Y l)*
          (aa (ck hq l))ᴴ):=
    linearMap_encoded_blockDiagonal (fun l:Shape n=> Fin (spechtDim l))
      (c1 n (qubits n+1) hq) (bQ (k:=k) hn (cq r x)) _
  simp_rw [hx]
  rw [ZbX,ZcJ]
  apply Zaj rfl
  intro l _
  exact CX hn hk hfit hq l _
end
section
open Matrix
lemma Ka {A B C:Type} [Fintype B] [Fintype C]
    (e:B ≃ C) (X:Op (A×B)):
    Zbr (Zai (Zcm (ZaB A) e)
      (Zcm (ZaB A) e) X)=Zbr X:=by
  ext a a'
  change (∑ c:C,X (a,e.symm c) (a',e.symm c))=∑ b:B,X (a,b) (a',b)
  exact e.symm.sum_comp (fun b=> X (a,b) (a',b))
lemma D5 {L:Type} (d:L → ℕ) (A B:L → Type)
    (e:(l:L) → A l ≃ B l) (X:Op (n1 d A)) (l:L):
    ix (fun l=> Fin (d l)×B l)
      (Zai (kA d A B e) (kA d A B e) X) l=
    Zai (Zcm (ZaB (Fin (d l))) (e l))
      (Zcm (ZaB (Fin (d l))) (e l))
      (ix (fun l=> Fin (d l)×A l) X l):=rfl
end
section
open Matrix
open scoped ComplexConjugate
lemma HG {A B:Type} [Fintype A] [Fintype B] (X:Op (A×B)):
    (Zbr X).trace=X.trace:=by
  change (∑ a:A,∑ b:B,X (a,b) (a,b))=∑ ab:A×B,X ab ab
  exact (Zbx (fun ab:A×B=> X ab ab)).symm
lemma FI {n k r d:ℕ} {kap:SpechtModel n}
    (hfit:k ≤ 2^r) (Sk:SchurTransform kap k) (hSk:Sk.U=b7 n r k hfit)
    (l:Shape n) (Y:Op (Fin (spechtDim l)×Fin (weylDim d l))):
    gv hfit l (Zbr Y)=
      aa (bD (n:=n) r hfit)*finishBranch Sk l Y*
        (aa (bD (n:=n) r hfit))ᴴ:=by
  by_cases hh:k < height l
  · simp only [gv,finishBranch,if_pos hh,HG]
  · rw [gv,if_neg hh,Gw]
    simp only [finishBranch,if_neg hh,replaceWeyl,hSk,ZaN,
      Zce,Zad]
lemma IP {n d:ℕ} (Y:Op (gY n d)) (l:Shape n):
    Zbr
      (measureLabel (Zai (cM n d) (cM n d) Y) l)=
      Zbr (ix
        (fun l:Shape n=> Fin (spechtDim l)×aB l.val d) Y l):=by
  change Zbr (ix
    (fun l:Shape n=> Fin (spechtDim l)×Fin (weylDim d l))
      (Zai (cM n d) (cM n d) Y) l)=_
  exact congrArg Zbr
    (D5 (@spechtDim n)
      (fun l=> aB l.val d) (fun l=> Fin (weylDim d l))
      (fun l=> eR l) Y l) |>.trans
        (Ka (eR (d:=d) l) _)
lemma CR {n k r d:ℕ} {kap:SpechtModel n}
    (hfit:k ≤ 2^r) (Sk:SchurTransform kap k) (hSk:Sk.U=b7 n r k hfit)
    (Y:Op (gY n d)):
    (∑ l:Shape n,gv hfit l
      (Zbr (ix
        (fun l:Shape n=> Fin (spechtDim l)×aB l.val d) Y l)))=
      aa (bD (n:=n) r hfit)*
        (∑ l:Shape n,finishBranch Sk l
          (measureLabel (Zai (cM n d) (cM n d) Y) l))*
        (aa (bD (n:=n) r hfit))ᴴ:=by
  rw [ZdB,ZeL]
  apply Zaj rfl
  intro l _
  rw [← IP Y l]
  exact FI hfit Sk hSk l _
end
section
open Matrix
open scoped ComplexConjugate
lemma OR {n r d:ℕ} (hfit:d ≤ 2^r) (X:Op (Word n d)):
    b7 n r d hfit*X*(b7 n r d hfit)ᴴ=
      Zai (cM n d) (cM n d)
        ((bd n r d hfit)ᴴ*
          Zai (bs n r d hfit) (bs n r d hfit) X*
          bd n r d hfit):=by
  let XB:Op (gC n r d):=
    Zai (bs n r d hfit) (bs n r d hfit) X
  have hx:Zai (bs n r d hfit).symm
      (bs n r d hfit).symm XB=X:=by
    ext i j
    simp only [XB,ZbZ,ZaY,Zbu]
  have H:=xf (cM n d)
    (bs n r d hfit).symm (bd n r d hfit)ᴴ XB
  rw [hx] at H
  simpa only [Zce,b7] using H.symm
end
section
open Matrix
open scoped ComplexConjugate
lemma Lm {n k d rd rk:ℕ} (hn:0 < n) (hk:1 ≤ k) (hkd:k ≤ d)
    (yF:d ≤ 2^rd) (Zt:k+n < 2^rk) (hq:n ≤ 2^(qubits n+1)) (X:Op (Word n d)):
    (Zaa (a4 n k):ℂ)⁻¹ •
      (∑ x:a4 n k,bQ (k:=k) hn (cq rk x)
        (aa (c1 n (qubits n+1) hq)*
          d4 (fun l:Shape n=> Fin (spechtDim l))
            (fun l=> aB l.val d)
            ((bd n rd d yF)ᴴ*
              Zai (bs n rd d yF) (bs n rd d yF) X*
              bd n rd d yF)*
          (aa (c1 n (qubits n+1) hq))ᴴ))=
      aa (bD (n:=n) rk (by omega:k ≤ 2^rk))*RTP n k d X*
        (aa (bD (n:=n) rk (by omega:k ≤ 2^rk)))ᴴ:=by
  obtain ⟨Sd,hSd⟩:=Ah hn (hk.trans hkd) yF
  obtain ⟨Sk,hSk⟩:=Ah hn hk (by omega:k ≤ 2^rk)
  let Y:Op (gY n d):=(bd n rd d yF)ᴴ*
    Zai (bs n rd d yF) (bs n rd d yF) X*
      bd n rd d yF
  have hY:Zai (cM n d) (cM n d) Y=
      Sd.U*X*Sd.Uᴴ:=by
    rw [hSd]
    exact (OR yF X).symm
  have hfinish:=CR (by omega:k ≤ 2^rk) Sk hSk Y
  rw [hY] at hfinish
  have aem:(∑ l:Shape n,finishBranch Sk l (measureLabel (Sd.U*X*Sd.Uᴴ) l))=RTP n k d X:=
    (theorem_5_3 n k d hn hk hkd (p5 n) Sd Sk).1 X
  rw [aem] at hfinish
  exact (CW hn hk Zt hq Y).trans hfinish
end
section
open Matrix
lemma Je {I a b:Type} [Fintype I] [Fintype a] [Fintype b]
    (F:I → Op a →ₗ[ℂ] Op b) (X:Op a) (j k:b):
    br F X j k=(Zaa I:ℂ)⁻¹ * ∑ i:I,F i X j k:=by
  simp only [br,zk,ZbJ,Zcf,smul_eq_mul]
  rw [← ZaM]
  congr 1
  exact Complex.ofReal_inv _
end
section
open Matrix
open scoped ComplexConjugate ENNReal
lemma CS {n k d rd rk:ℕ} (hn:0 < n) (a:ℕ)
    (hfit:d ≤ 2^rd) (X:Op (Word n d)):
    g6 k rd rk a hn hfit X=
      (Zaa (Bits (aF n k a)):ℂ)⁻¹ •
        (∑ seed:Bits (aF n k a),bQ (k:=k) hn
          (dD n k rk a seed) (f_ hn hfit X)):=by
  have H:=IK
    (b2 n rd (qubits n+1)) (fW n k rk a)
    (cY n rd hn) (cC n k rk a hn)
    (iS n rd d hfit) (fu n k rk a) X
  have hi:=Lk (n:=n) (k:=k) (r:=rk) (a:=a)
  have H':e9 (cC n k rk a hn)
      (aJ (fW n k rk a) (fun _=> false))
      (fu n k rk a) (f_ hn hfit X)=
      e9 (cC n k rk a hn) (fH n k rk a)
        (fu n k rk a) (f_ hn hfit X):=
    congrArg (fun E:Bits (n*((qubits n+1)+(qubits n+1))) ↪ Bits (aw n k rk a)=>
      e9 (cC n k rk a hn) E
        (fu n k rk a) (f_ hn hfit X)) hi.symm
  exact H.trans (H'.trans ((wM (cC n k rk a hn)
    (fH n k rk a) (fu n k rk a)
      (f_ hn hfit X)).trans (CQ hn a _)))
lemma implementationChoiceChannel_isQuantumChannel {n k d rd rk:ℕ} (hn:0 < n)
    (hfit:d ≤ 2^rd) (x:a4 n k):
    Zbl (kG (k:=k) (rk:=rk) hn hfit x):=
  quantumChannel_comp _ _ (Bt hn _) (A9 hn hfit)
lemma zC {I A B:Type} [Fintype I] [Fintype A] [Fintype B]
    (F:I → Op A →ₗ[ℂ] Op B) (X:Op A):
    br F X=(Zaa I:ℂ)⁻¹ • (∑ i:I,F i X):=by
  ext y z
  simp only [Zcf,ZbJ,Zco,Zcn,smul_eq_mul]
  exact Je F X y z
lemma xt {n k d rd rk:ℕ} (hn:0 < n) (hk:1 ≤ k) (hkd:k ≤ d)
    (yF:d ≤ 2^rd) (Zt:k+n < 2^rk) (X:Op (Word n d)):
    br (kG (k:=k) (rk:=rk) hn yF) X=
      aa (bD (n:=n) rk (by omega:k ≤ 2^rk))*RTP n k d X*
        (aa (bD (n:=n) rk (by omega:k ≤ 2^rk)))ᴴ:=by
  rw [zC]
  have H:=I3 hn (hk.trans hkd) yF (gw n).le X
  have H':=congrArg (fun Z:Op (Bits (n*((qubits n+1)+(qubits n+1))))=>
    (Zaa (a4 n k):ℂ)⁻¹ •
      (∑ x:a4 n k,bQ (k:=k) hn (cq rk x) Z)) H
  exact H'.trans (Lm hn hk hkd yF Zt (gw n).le X)
lemma GU {n k d rd rk:ℕ} (hn:0 < n) (hk:1 ≤ k) (a:ℕ)
    (yF:d ≤ 2^rd) (yJ:∀ i,ch (b5 n k i) ≤ rk)
    (X:Op (Word n d)):
    g6 k rd rk a hn yF X=
      br (fun seed:Bits (aF n k a)=>
        kG (k:=k) (rk:=rk) hn yF (pg hk a seed)) X:=by
  rw [CS,zC]
  apply congrArg (fun Z:Op (Bits (n*rk))=> (Zaa (Bits (aF n k a)):ℂ)⁻¹ • Z)
  apply Zaj rfl
  intro seed _
  have hw:dD n k rk a seed=cq rk (pg hk a seed):=by
    funext p
    exact congrFun (HW hk a yJ seed p.1) p.2
  exact congrArg (fun choices=> bQ (k:=k) hn choices (f_ hn yF X)) hw
end
section
open Matrix
open scoped ComplexConjugate ENNReal
lemma GS {n k d rd rk:ℕ} (hn:0 < n) (hk:1 ≤ k) (hkd:k ≤ d)
    (a:ℕ) (yF:d ≤ 2^rd) (Zt:k+n < 2^rk)
    (yJ:∀ i,ch (b5 n k i) ≤ rk):
    diamond (fun X:Op (Word n d)=> g6 k rd rk a hn yF X-
      aa (bD (n:=n) rk (by omega:k ≤ 2^rk))*RTP n k d X*
        (aa (bD (n:=n) rk (by omega:k ≤ 2^rk)))ᴴ) ≤
      ZaX (((2:ℝ)^a)⁻¹):=by
  letI:Nonempty (Fin d):=⟨⟨0,by omega⟩⟩
  let F:=kG (k:=k) (rk:=rk) hn yF
  have hF:∀ x,Zbl (F x):=
    implementationChoiceChannel_isQuantumChannel hn yF
  have H:=Ll (A:=Word n d) (B:=Bits (n*rk)) hk a F hF
  have abE:(fun X:Op (Word n d)=> g6 k rd rk a hn yF X-
      aa (bD (n:=n) rk (by omega:k ≤ 2^rk))*RTP n k d X*
        (aa (bD (n:=n) rk (by omega:k ≤ 2^rk)))ᴴ)=
      (fun X:Op (Word n d)=> br
        (fun seed:Bits (aF n k a)=> F (pg hk a seed)) X-
          br F X):=by
    funext X
    exact congrArg₂ (fun A B:Op (Bits (n*rk))=> A-B)
      (GU hn hk a yF yJ X)
      (xt hn hk hkd yF Zt X).symm
  rw [abE]
  exact H
end
section
lemma BT {v w:ℕ} (e:Fin v ↪ Fin w) (env:aS e → Bool):
    dT e (aJ e env):=by
  constructor
  · intro x;exact congrArg ZaU (aR e env x)
  · intro x y
    exact (congrArg Zbb (aR e env x)).trans
      (congrArg Zbb (aR e env y)).symm
lemma Nc {v w:ℕ} (e:Fin v ↪ Fin w):
    aJ e (fun _=> false) (fun _=> false)=(fun _=> false):=by
  apply (aU e).injective
  rw [aR]
  rfl
lemma LM {u v w:ℕ} (e:Fin u ↪ Fin v) (f:Fin v ↪ Fin w):
    (aJ e (fun _=> false)).trans (aJ f (fun _=> false))=
      aJ (e.trans f) (fun _=> false):=by
  have hp:=x3 (BT e (fun _=> false))
    (BT f (fun _=> false))
  have hz:(aJ e (fun _=> false)).trans (aJ f (fun _=> false)) (fun _=> false)=(fun _=> false):=by
    change aJ f (fun _=> false) (aJ e (fun _=> false) (fun _=> false))=(fun _=> false)
    rw [Nc,Nc]
  rw [xv hp]
  congr 1
  funext j
  exact congrFun hz j.val
end
section
open Matrix
open scoped ComplexConjugate
open BooleanPrograms
lemma Oy {n q r:ℕ} (h:q ≤ r) (i:Fin n) (b:Fin q):
    gZ n q r h (finProdFinEquiv (i,b))=finProdFinEquiv (i,Zaz h b):=by
  simp only [gZ,Zbz,ZbB,
    Zah,ZeN,Zas,Prod.map_apply]
  rfl
lemma W9 {n d:ℕ} (x:Word n d):encodedWord x=c_ (qubits d) x:=by
  by_cases h:qubits d=0
  · funext i
    have hi:=i.isLt
    change i.val < n*qubits d at hi
    rw [h,Zdz] at hi
    omega
  · funext i
    rw [encodedWord,dif_neg h]
    rfl
lemma RF {n d q r:ℕ} (h:q ≤ r) (x:Word n d):
    (fun i=> c_ r x (gZ n q r h i))=c_ q x:=by
  funext j
  obtain ⟨⟨i,b⟩,rfl⟩:=(finProdFinEquiv:Fin n×Fin q ≃ _).surjective j
  rw [Oy]
  simp only [c_,gB,Zah,au,Zdb]
lemma F4 {n d r:ℕ} (h:qubits d ≤ r) (x:Word n d):
    c_ r x=aJ (gZ n (qubits d) r h) (fun _=> false) (encodedWord x):=by
  apply (aU (gZ n (qubits d) r h)).injective
  rw [aR]
  apply ZaA
  · exact (RF h x).trans (W9 x).symm
  · funext j
    obtain ⟨⟨i,b⟩,hj⟩:=(finProdFinEquiv:Fin n×Fin r ≃ _).surjective j.val
    have hb:qubits d ≤ b.val:=by
      by_contra hnot
      have hlt:b.val < qubits d:=Nat.lt_of_not_ge hnot
      apply j.property (finProdFinEquiv (i,⟨b.val,hlt⟩))
      rw [Oy]
      exact hj
    change c_ r x j.val=false
    rw [← hj]
    simp only [c_,gB,Zah,au]
    exact Zer ((x i).isLt.trans_le
      ((ZeM (by decide:1 < 2) d).trans (Zbo (by decide) hb)))
lemma Gc (n d:ℕ):encodingMatrix n d=aa (nI n d):=by
  ext z x
  simp only [encodingMatrix,aa,nI,Zas]
  split_ifs <;> rfl
lemma Mp {n d r:ℕ} (hfit:d ≤ 2^r) (h:qubits d ≤ r):
    bD (n:=n) r hfit=(nI n d).trans
      (aJ (gZ n (qubits d) r h) (fun _=> false)):=by
  apply ZbT
  intro x
  exact F4 h x
lemma Od {n d r:ℕ} (hfit:d ≤ 2^r) (h:qubits d ≤ r) (X:Op (Word n d)):
    discard (aL (gZ n (qubits d) r h))
      (aa (bD (n:=n) r hfit)*X*
        (aa (bD (n:=n) r hfit))ᴴ)=encode n d X:=by
  rw [Mp hfit h]
  have H:=GY (gZ n (qubits d) r h)
    (fun _=> false) (nI n d) X
  simp only [encode,Gc]
  convert H using 1 <;> congr 1
end
section
lemma Hd (n r q:ℕ):
    lb n r q=aJ (nh n r q) (fun _=> false):=by
  have hz:lb n r q (fun _=> false)=(fun _=> false):=by
    funext j
    obtain ⟨w,rfl⟩:=(Zaf (o9 n r q)).surjective j
    simp only [lb,Zas,bw,finiteWireEncoding_apply,
      Zah]
    rcases w with i|(i|(i|(i|(i|i)))) <;> rfl
  rw [xv (AH n r q)]
  congr 1
  funext j
  exact congrFun hz j.val
lemma HV {n k d rd rk a:ℕ} (hfit:d ≤ 2^rd) (h:qubits d ≤ rd):
    gL k rd rk a hfit=(nI n d).trans
      (aJ (qj n k d rd rk a h) (fun _=> false)):=by
  let low:=gZ n (qubits d) rd h
  let raw:=nh n rd (qubits n+1)
  let old:=bU (b2 n rd (qubits n+1))
    (fW n k rk a)
  have he:((aJ low (fun _=> false)).trans (aJ raw (fun _=> false))).trans
      (aJ old (fun _=> false))=aJ ((low.trans raw).trans old) (fun _=> false):=by
    rw [LM,LM]
  apply ZbT
  intro x
  calc
    _=aJ old (fun _=> false) (lb n rd (qubits n+1) (c_ rd x)):=rfl
    _=aJ old (fun _=> false)
        (aJ raw (fun _=> false) (aJ low (fun _=> false) (encodedWord x))):=by
      rw [Hd,F4 h x]
    _=_:=congrArg (fun E:Bits (inputQubits n d) ↪ Bits (bH n k rd rk a)=> E (encodedWord x)) he
end
section
open Matrix
open scoped ComplexConjugate ENNReal
lemma unitaryBasisChannel_selected {A:Type} [Fintype A] {w b c:ℕ}
    (U:Zab (Bits w) ℂ) (input:A ↪ Bits w) (output:Fin b ↪ Fin w)
    (select:Fin c ↪ Fin b) (X:Op A):
    e9 U input (select.trans output) X=
      discard (aL select) (e9 U input output X):=by
  rw [wM,zl]
  exact congrArg (fun Z:Op (Bits b)=> discard (aL select) Z)
    (wM U input output X).symm
lemma FJ {n k d rd rk:ℕ} (hn:0 < n) (a:ℕ)
    (hfit:d ≤ 2^rd) (ZJ:qubits k ≤ rk) (X:Op (Word n d)):
    gm k rd rk a hn hfit ZJ X=
      discard (aL (gZ n (qubits k) rk ZJ))
        (g6 k rd rk a hn hfit X):=
  unitaryBasisChannel_selected _ _ _ _ X
lemma Eb {n k d rd rk:ℕ} (hn:0 < n) (hk:1 ≤ k) (hkd:k ≤ d)
    (a:ℕ) (yF:d ≤ 2^rd) (Zt:k+n < 2^rk) (ZJ:qubits k ≤ rk)
    (yJ:∀ i,ch (b5 n k i) ≤ rk):
    diamond (fun X:Op (Word n d)=> gm k rd rk a hn yF ZJ X-encode n k (RTP n k d X)) ≤
      ZaX (((2:ℝ)^a)⁻¹):=by
  letI:Nonempty (Fin d):=⟨⟨0,by omega⟩⟩
  let J:=g6 k rd rk a hn yF
  let I:=br (kG (k:=k) (rk:=rk) hn yF)
  let D:=p8 (j7 (gZ n (qubits k) rk ZJ))
  have hD:Zbl D:=yA _
  have Zy (Y:Op (Bits (n*rk))):D Y=discard (aL (gZ n (qubits k) rk ZJ)) Y:=
    (xN _ Y).trans (xA _ Y)
  have adu:((J-I:Op (Word n d) →ₗ[ℂ] Op (Bits (n*rk))):Op (Word n d) → Op (Bits (n*rk)))=
      (fun X=> g6 k rd rk a hn yF X-
        aa (bD (n:=n) rk (by omega:k ≤ 2^rk))*RTP n k d X*
          (aa (bD (n:=n) rk (by omega:k ≤ 2^rk)))ᴴ):=by
    funext X
    exact congrArg (fun Z:Op (Bits (n*rk))=> J X-Z)
      (xt hn hk hkd yF Zt X)
  have hT:diamond (J-I) ≤ ZaX (((2:ℝ)^a)⁻¹):=by
    rw [adu]
    exact GS hn hk hkd a yF Zt yJ
  have abE:(fun X:Op (Word n d)=> gm k rd rk a hn yF ZJ X-
      encode n k (RTP n k d X))=(fun X=> D ((J-I) X)):=by
    funext X
    have aas:gm k rd rk a hn yF ZJ X=D (J X):=
      (FJ hn a yF ZJ X).trans (Zy (J X)).symm
    have aci:D (I X)=encode n k (RTP n k d X):=
      (congrArg D (xt hn hk hkd yF Zt X)).trans
        ((Zy _).trans (Od (by omega:k ≤ 2^rk) ZJ (RTP n k d X)))
    exact (congrArg₂ (fun A B:Op (Bits (inputQubits n k))=> A-B) aas aci.symm).trans
      (D.map_sub (J X) (I X)).symm
  rw [abE]
  exact (C8 D hD (J-I)).trans hT
end
section
open Matrix
lemma Jq {n k rd rk:ℕ} (hn:0 < n) (hk:1 ≤ k)
    (hrd:0 < rd) (hrk:0 < rk) (a precision:ℕ)
    (yJ:∀ i,ch (b5 n k i) ≤ rk):
    ∃ (V:Zab (Bits (bH n k rd rk a)) ℂ)
      (C:Circuit (bH n k rd rk a) (bH n k rd rk a)),
      circuitSize C ≤ lA n k rd rk a precision ∧ (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*(V:Op (Bits (bH n k rd rk a))) ∧
      ∀ x y,‖(V:Op (Bits (bH n k rd rk a))) x y-
        (m_ n k rd rk a hn:Op (Bits (bH n k rd rk a))) x y‖ ≤ ((2:ℝ)^precision)⁻¹:=by
  exact clean_implementationJointCircuit hn hk hrd hrk a precision yJ
end
section
lemma y7 {I:Type} {F n r accuracy:I → ℕ}
    (hF:∀ x,1 ≤ F x) (hn:NaturalPolynomialBound F n) (hr:NaturalPolynomialBound F r)
    (ha:NaturalPolynomialBound F accuracy):
    NaturalPolynomialBound F (fun x=> eg (n x) (r x) (accuracy x)):=by
  have hw:=w3 hF hn hr
  have hi:NaturalPolynomialBound F (fun x=> aH (n x) (r x)):=by
    simp only [yl]
    with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
  have hp:NaturalPolynomialBound F (fun x=> accuracy x+(aH (n x) (r x)+2)*2):=by with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
  have hout:=y_ hF hn hr hp
  have hinit:=Ac hF hn hr
  dsimp only [eg]
  with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
end
section
lemma w0 {I:Type} {F n r:I → ℕ}
    (hF:∀ x,1 ≤ F x) (hn:NaturalPolynomialBound F n) (hr:NaturalPolynomialBound F r):
    NaturalPolynomialBound F (fun x=> ai (n x) (r x)):=by
  have hw:=w3 hF hn hr
  have hi:NaturalPolynomialBound F (fun x=> aH (n x) (r x)):=by
    simp only [yl]
    with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
  simp only [Kk]
  with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
lemma EM {I:Type} {F n r:I → ℕ}
    (hF:∀ x,1 ≤ F x) (hn:NaturalPolynomialBound F n) (hr:NaturalPolynomialBound F r):
    NaturalPolynomialBound F (fun x=> HookContent.slotTableauGridCost (n x) (r x)):=by
  have hbase:NaturalPolynomialBound F (fun x=> n x+r x+2):=by with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
  have hout:=HookContent.Rb.comp (fun x=> (n x,r x)) hbase
  have hw:NaturalPolynomialBound F (fun x=> Zaa (HookContent.WordFrame (n x) (r x))):=by
    simp only [HookContent.WordFrame,HookGrid,Zck,ZaL,Zan]
    with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
  unfold HookContent.slotTableauGridCost
  with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
lemma w1 {I:Type} {F n r size:I → ℕ}
    (hF:∀ x,1 ≤ F x) (hn:NaturalPolynomialBound F n) (hr:NaturalPolynomialBound F r)
    (hs:NaturalPolynomialBound F size):
    NaturalPolynomialBound F (fun x=> kx (n x) (r x) (size x)):=by
  have hw:=w0 hF hn hr
  unfold kx
  with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
lemma Ep {I:Type} {F n:I → ℕ}
    (hF:∀ x,1 ≤ F x) (hn:NaturalPolynomialBound F n):NaturalPolynomialBound F (fun x=> sv (n x)):=by
  have hq:=hn.xE
  unfold sv qubits
  with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
lemma BJ {I:Type} {F n r accuracy:I → ℕ}
    (hF:∀ x,1 ≤ F x) (hn:NaturalPolynomialBound F n) (hr:NaturalPolynomialBound F r)
    (ha:NaturalPolynomialBound F accuracy):
    NaturalPolynomialBound F (fun x=> ew (n x) (r x) (accuracy x)):=by
  have hw:=w0 hF hn hr
  have hp:=y7 hF hn hr ha
  have hhi:NaturalPolynomialBound F (fun x=> n x*r x*7):=by with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
  have hh:=w1 hF hn hr hhi
  have ht:=w1 hF hn hr (EM hF hn hr)
  have hv:=w1 hF hn hr (show NaturalPolynomialBound F (fun _=> 4) from by with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _)
  have hs:=w1 hF hn hr (Ep hF hn)
  unfold ew
  with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
lemma z0 {I:Type} {F n r accuracy:I → ℕ}
    (hF:∀ x,1 ≤ F x) (hn:NaturalPolynomialBound F n) (hr:NaturalPolynomialBound F r)
    (ha:NaturalPolynomialBound F accuracy):
    NaturalPolynomialBound F (fun x=> jN (n x) (r x) (accuracy x)):=by
  have hw:=w0 hF hn hr
  have hp:NaturalPolynomialBound F (fun x=> accuracy x+(ai (n x) (r x)+2)*5):=by with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
  have hc:=BJ hF hn hr hp
  unfold jN
  with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
end
section
lemma Xa {eps:ℝ} (aaE:0 < eps):
    2*((2:ℝ)^jZ eps)⁻¹ ≤ eps:=by
  have h2:0 < Zbm 2:=Real.log_pos (by norm_num)
  have hc:Zbm (2/eps)/Zbm 2 ≤ (jZ eps:ℝ):=Nat.le_ceil _
  have hl:Zbm (2/eps) ≤ (jZ eps:ℝ)*Zbm 2:=(div_le_iff₀ h2).mp hc
  have hp:2/eps ≤ (2:ℝ)^jZ eps:=by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    simpa only [Real.log_pow] using hl
  have hm:2 ≤ (2:ℝ)^jZ eps*eps:=(div_le_iff₀ aaE).mp hp
  change 2/((2:ℝ)^jZ eps) ≤ eps
  exact (div_le_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using hm)
lemma QD {eps:ℝ} (aaE:0 < eps) (hunit:eps ≤ 1):
    (jZ eps:ℝ) ≤ Zbm (1/eps)/Zbm 2+2:=by
  have h2:0 < Zbm 2:=Real.log_pos (by norm_num)
  have abb:1 ≤ 2/eps:=(one_le_div aaE).mpr (by linarith)
  have hn:0 ≤ Zbm (2/eps)/Zbm 2:=div_nonneg (Real.log_nonneg abb) h2.le
  have hc:(jZ eps:ℝ) ≤ Zbm (2/eps)/Zbm 2+1:=(Nat.ceil_lt_add_one hn).le
  have he:2/eps=2*(1/eps):=by ring
  rw [he,Real.log_mul (by norm_num) (one_div_ne_zero aaE.ne'),add_div,div_self h2.ne'] at hc
  linarith
end
section
lemma Kj:0 < implementationResourceScale:=by
  have h2:0 < Zbm 2:=Real.log_pos (by norm_num)
  unfold implementationResourceScale
  positivity
lemma Mw {n k d:ℕ} {eps:ℝ}
    (hd:1 ≤ d) (hkd:k ≤ d) (aaE:0 < eps) (hunit:eps ≤ 1):
    ((n+bF n d+bF n k+jZ eps+2:ℕ):ℝ) ≤
      implementationResourceScale*((n:ℝ)+Zbm d+Zbm (1/eps)+2):=by
  have h2:0 < Zbm 2:=Real.log_pos (by norm_num)
  have hi:0 ≤ (Zbm 2)⁻¹:=inv_nonneg.mpr h2.le
  have hld:0 ≤ Zbm d:=Real.log_nonneg (by exact_mod_cast hd)
  have hle:0 ≤ Zbm (1/eps):=Real.log_nonneg ((one_le_div aaE).mpr hunit)
  have hn:0 ≤ (n:ℝ):=ZbU _
  have hrd:=FH n d hd
  have ha:=QD aaE hunit
  have hk:(bF n k:ℝ) ≤ (bF n d:ℝ):=by
    exact_mod_cast NY (n:=n) hkd
  simp only [Zcw,Zed,implementationResourceScale,div_eq_mul_inv] at *
  nlinarith [mul_nonneg hi hn,mul_nonneg hi hle,mul_nonneg hi hld]
lemma implementationPolynomial_bound {n k d c K:ℕ} {eps:ℝ}
    (hd:1 ≤ d) (hkd:k ≤ d) (aaE:0 < eps) (hunit:eps ≤ 1):
    (c:ℝ)*((n+bF n d+bF n k+jZ eps+2:ℕ):ℝ)^K ≤
      polyBound (((c:ℝ)+1)*implementationResourceScale^K) K n d eps:=by
  have hb:=Mw (n:=n) hd hkd aaE hunit
  have hc:(c:ℝ) ≤ (c:ℝ)+1:=by linarith
  have hpow:=pow_le_pow_left₀ (by positivity) hb K
  calc
    _ ≤ ((c:ℝ)+1)*
        (implementationResourceScale*((n:ℝ)+Zbm d+Zbm (1/eps)+2))^K:=
      mul_le_mul hc hpow (by positivity) (by positivity)
    _=_:=by simp only [polyBound,mul_pow,mul_assoc]
lemma Ea (c K:ℕ):
    0 < ((c:ℝ)+1)*implementationResourceScale^K:=by
  exact mul_pos (by positivity) (pow_pos Kj _)
end
section
lemma z2 {I:Type} {F n r a:I → ℕ}
    (hF:∀ x,1 ≤ F x) (hn:NaturalPolynomialBound F n) (hr:NaturalPolynomialBound F r)
    (ha:NaturalPolynomialBound F a):
    NaturalPolynomialBound F (fun x=> h7 (n x) (r x) (a x)):=by
  have ht':NaturalPolynomialBound F (fun x=> a x+n x*n x+n x+2):=by with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
  have ht:=ht'.mono (fun x=> implementationTrials_bound (n x) (a x))
  unfold h7
  with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
lemma xh {I:Type} {F n k r a:I → ℕ}
    (hF:∀ x,1 ≤ F x) (hn:NaturalPolynomialBound F n) (hr:NaturalPolynomialBound F r)
    (hs:NaturalPolynomialBound F (fun x=> aF (n x) (k x) (a x))):
    NaturalPolynomialBound F (fun x=> aw (n x) (k x) (r x) (a x)):=by
  have hw:=w0 hF hn hr
  dsimp only [aw]
  with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
lemma zy {I:Type} {F n k r a precision:I → ℕ}
    (hF:∀ x,1 ≤ F x) (hn:NaturalPolynomialBound F n) (hr:NaturalPolynomialBound F r)
    (ha:NaturalPolynomialBound F a) (hp:NaturalPolynomialBound F precision)
    (hs:NaturalPolynomialBound F (fun x=> aF (n x) (k x) (a x))):
    NaturalPolynomialBound F (fun x=> d1 (n x) (k x) (r x) (a x) (precision x)):=by
  have hw:=xh hF hn hr hs
  have hd:=z0 hF hn hr hp
  have hc:=z2 hF hn hr ha
  unfold d1
  with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
lemma zx {I:Type} {F n k r a precision:I → ℕ}
    (hF:∀ x,1 ≤ F x) (hn:NaturalPolynomialBound F n) (hr:NaturalPolynomialBound F r)
    (ha:NaturalPolynomialBound F a) (hp:NaturalPolynomialBound F precision)
    (hs:NaturalPolynomialBound F (fun x=> aF (n x) (k x) (a x))):
    NaturalPolynomialBound F (fun x=> i0 (n x) (k x) (r x) (a x) (precision x)):=by
  have hw:=xh hF hn hr hs
  have hm:NaturalPolynomialBound F (fun x=> precision x+(aw (n x) (k x) (r x) (a x)+2)*3):=by with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
  have hc:=zy hF hn hr ha hm hs
  unfold i0
  with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
lemma ye {I:Type} {F n k rd rk a:I → ℕ}
    (hF:∀ x,1 ≤ F x) (hn:NaturalPolynomialBound F n)
    (hrd:NaturalPolynomialBound F rd) (hrk:NaturalPolynomialBound F rk)
    (hs:NaturalPolynomialBound F (fun x=> aF (n x) (k x) (a x))):
    NaturalPolynomialBound F (fun x=> bH (n x) (k x) (rd x) (rk x) (a x)):=by
  have hw₁:=xh hF hn hrk hs
  have hq:NaturalPolynomialBound F (fun x=> qubits (n x)+1):=by
    have hc:=hn.xE
    unfold qubits
    with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
  have hw₀:=wW hF hn hrd hq
  have hsum:NaturalPolynomialBound F (fun x=> aw (n x) (k x) (rk x) (a x)+
      aD (n x) (rd x) (qubits (n x)+1)):=by with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
  exact hsum.mono (fun x=> sharedRegisterWidth_le _ _)
lemma zG {I:Type} {F n k rd rk a precision:I → ℕ}
    (hF:∀ x,1 ≤ F x) (hn:NaturalPolynomialBound F n)
    (hrd:NaturalPolynomialBound F rd) (hrk:NaturalPolynomialBound F rk)
    (ha:NaturalPolynomialBound F a) (hp:NaturalPolynomialBound F precision)
    (hs:NaturalPolynomialBound F (fun x=> aF (n x) (k x) (a x))):
    NaturalPolynomialBound F (fun x=> lA (n x) (k x) (rd x) (rk x) (a x) (precision x)):=by
  have hw:=ye hF hn hrd hrk hs
  have hm:NaturalPolynomialBound F (fun x=> precision x+(bH (n x) (k x) (rd x) (rk x) (a x)+2)*2):=by with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
  have hi:=x7 hF hn hrd hm
  have ho:=zx hF hn hrk ha hm hs
  unfold lA iR
  with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
lemma zH {I:Type} {F n k rd rk a:I → ℕ}
    (hF:∀ x,1 ≤ F x) (hn:NaturalPolynomialBound F n)
    (hrd:NaturalPolynomialBound F rd) (hrk:NaturalPolynomialBound F rk)
    (ha:NaturalPolynomialBound F a)
    (hs:NaturalPolynomialBound F (fun x=> aF (n x) (k x) (a x))):
    NaturalPolynomialBound F (fun x=> lB (n x) (k x) (rd x) (rk x) (a x)):=by
  have hw:=ye hF hn hrd hrk hs
  have hp:NaturalPolynomialBound F (fun x=> a x+10*bH (n x) (k x) (rd x) (rk x) (a x)+1):=by with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
  have hc:=zG hF hn hrd hrk ha hp hs
  unfold lB
  with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
lemma Ec:
    ∃ c K:ℕ,∀ n k d a:ℕ,1 ≤ k →
      lB n k (bF n d) (bF n k) a ≤
        c*(n+bF n d+bF n k+a+2)^K:=by
  let I:={x:ℕ×ℕ×ℕ×ℕ // 1 ≤ x.2.1}
  let n:I → ℕ:=fun x=> x.val.1
  let k:I → ℕ:=fun x=> x.val.2.1
  let d:I → ℕ:=fun x=> x.val.2.2.1
  let a:I → ℕ:=fun x=> x.val.2.2.2
  let rd:I → ℕ:=fun x=> bF (n x) (d x)
  let rk:I → ℕ:=fun x=> bF (n x) (k x)
  let F:I → ℕ:=fun x=> n x+rd x+rk x+a x+2
  have hF:∀ x,1 ≤ F x:=by intro x;dsimp only [F];omega
  have hn:NaturalPolynomialBound F n:=(NaturalPolynomialBound.base F).mono (by intro x;dsimp only [F];omega)
  have hrd:NaturalPolynomialBound F rd:=(NaturalPolynomialBound.base F).mono (by intro x;dsimp only [F];omega)
  have hrk:NaturalPolynomialBound F rk:=(NaturalPolynomialBound.base F).mono (by intro x;dsimp only [F];omega)
  have ha:NaturalPolynomialBound F a:=(NaturalPolynomialBound.base F).mono (by intro x;dsimp only [F];omega)
  have hs':NaturalPolynomialBound F (fun x=> (n x*n x+n x)*(a x+n x*n x+n x+2)*rk x):=by with_reducible repeat' first | assumption | apply PPA (by assumption) | apply PPM | apply PPP | apply PPS | apply PPC | exact PPK _ _
  have hs:NaturalPolynomialBound F (fun x=> aF (n x) (k x) (a x)):=
    hs'.mono (fun x=> implementationSeedWidth_bound (a x) (implementationChoice_rejectionWidth x.property))
  obtain ⟨c,K,h⟩:=zH hF hn hrd hrk ha hs
  exact ⟨c,K,fun N k d a hk=> h ⟨(N,k,d,a),hk⟩⟩
end
section
open Matrix
open scoped Matrix ComplexConjugate
lemma NN {n w b:ℕ} (C:Circuit w w) (hn:n ≤ w) (e:Fin b ↪ Fin w)
    (ho:∀ i,(C.output i).val=i.val) (U:Op (Bits w))
    (hC:circuitUnitary C*inputEmbedding C=inputEmbedding C*U) (X:Op (Bits n)):
    circuitChannel (iD (lX C hn) e) X=
      discard (aL e) ((U*aa (aZ n w hn))*X*
        (U*aa (aZ n w hn))ᴴ):=by
  rw [G8]
  exact congrArg (fun Y:Op (Bits w)=>discard (aL e) Y)
    (GC C hn ho U hC X)
end
section
open Matrix
open BooleanPrograms
lemma Sa {w:ℕ} (s:Zae (Fin w)):
    ∃ C:Circuit w w,circuitSize C ≤ 27*w ∧ (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*(ah (kW s):Op (Bits w)):=by
  simpa only [ZbG,Zdz] using
    clean_booleanPermutationCircuit (kW s) (hp_wire s.symm) (hp_wire s)
lemma Oz {a w:ℕ} (ha:a ≤ w) (e:Fin a ↪ Fin w)
    (s:Zae (Fin w)) (hs:∀ i:Fin a,s (Zaz ha i)=e i) (x:Bits a):
    kW s (aZ a w ha x)=aJ e (fun _=> false) x:=by
  apply (aU e).injective
  rw [aR]
  apply ZaA
  · funext i
    have hi:s.symm (e i)=Zaz ha i:=s.symm_apply_eq.mpr (hs i).symm
    change aZ a w ha x (s.symm (e i))=x i
    rw [hi]
    change (if h:i.val < a then x ⟨i.val,h⟩ else false)=x i
    rw [dif_pos i.isLt]
  · funext j
    change aZ a w ha x (s.symm j.val)=false
    have hj:¬(s.symm j.val).val < a:=by
      intro hlt
      let i:Fin a:=⟨(s.symm j.val).val,hlt⟩
      have he:Zaz ha i=s.symm j.val:=Zak rfl
      have he':e i=j.val:=(hs i).symm.trans (by rw [he,Zbu])
      exact j.property i he'
    change (if h:(s.symm j.val).val < a then x ⟨(s.symm j.val).val,h⟩ else false)=false
    rw [dif_neg hj]
lemma Jg {a w:ℕ} (ha:a ≤ w) (e:Fin a ↪ Fin w):
    ∃ (s:Zae (Fin w)) (C:Circuit w w),circuitSize C ≤ 27*w ∧
      (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*(ah (kW s):Op (Bits w)) ∧
      (ah (kW s):Op (Bits w))*aa (aZ a w ha)=
        aa (aJ e (fun _=> false)):=by
  obtain ⟨s,hs⟩:=Equiv.Perm.exists_extending_pair (Zaz ha) e (Fin.castLE_injective ha) e.injective
  obtain ⟨C,yu,hout,xZ⟩:=Sa s
  exact ⟨s,C,yu,hout,xZ,xL _ _ _ (Oz ha e s hs)⟩
end
section
open Matrix
open scoped ComplexConjugate
lemma Po {a b w:ℕ} (ha:a ≤ w)
    (input:Fin a ↪ Fin w) (output:Fin b ↪ Fin w) (C:Circuit w w)
    (ho:∀ i,(C.output i).val=i.val) (U:Op (Bits w))
    (hC:circuitUnitary C*inputEmbedding C=inputEmbedding C*U):
    ∃ D:Circuit a b,circuitSize D ≤ 27*w+circuitSize C ∧
      ∀ X:Op (Bits a),circuitChannel D X=
        discard (aL output)
          ((U*aa (aJ input (fun _=> false)))*X*
            (U*aa (aJ input (fun _=> false)))ᴴ):=by
  obtain ⟨s,P,yu,hout,xZ,aaa⟩:=Jg ha input
  let B:=b8 P C
  have hB:=composeCircuit_clean_intertwines P C hout
    (ah (kW s):Op (Bits w)) U xZ hC
  have hBo:=wE P C hout ho
  refine ⟨iD (lX B ha) output,?_,?_⟩
  · change circuitSize (b8 P C) ≤ _
    rw [wN]
    exact Zek yu _
  · intro X
    rw [NN B ha output hBo _ hB]
    have he:(U*(ah (kW s):Op (Bits w)))*
        aa (aZ a w ha)=U*aa (aJ input (fun _=> false)):=by
      rw [Zad,aaa]
    rw [he]
end
section
open Matrix
open scoped ComplexConjugate ENNReal
lemma Fh {n k d rd rk:ℕ} (hn:0 < n) (hk:1 ≤ k) (hd:1 ≤ d)
    (hrd:0 < rd) (hrk:0 < rk) (a:ℕ) (yF:d ≤ 2^rd)
    (aau:qubits d ≤ rd) (Zw:qubits k ≤ rk)
    (yJ:∀ i,ch (b5 n k i) ≤ rk):
    ∃ C:Circuit (inputQubits n d) (inputQubits n k),
      circuitSize C ≤ lB n k rd rk a ∧
      diamond (fun X:Op (Word n d)=> circuitChannel C (encode n d X)-
        gm k rd rk a hn yF Zw X) ≤ ZaX (((2:ℝ)^a)⁻¹):=by
  letI:Nonempty (Fin d):=⟨⟨0,hd⟩⟩
  let W:=bH n k rd rk a
  let input:=qj n k d rd rk a aau
  let output:=implementationPhysicalOutputSelection n k rd rk a Zw
  have aaa:inputQubits n d ≤ W:=by
    have H:=ZfG input input.injective
    simpa only [Zan] using H
  obtain ⟨V,B,hs,ho,hc,he⟩:=Jq hn hk hrd hrk a (a+10*W+1) yJ
  obtain ⟨C,yu,hC⟩:=Po aaa input output B ho
    (V:Op (Bits W)) hc
  refine ⟨C,yu.trans (Zcu hs (27*W)),?_⟩
  have hE:aa (aJ input (fun _=> false))*encodingMatrix n d=
      aa (gL k rd rk a yF):=by
    rw [Gc,inclusion_mul_inclusion,HV yF aau]
  have hM:((V:Op (Bits W))*aa (aJ input (fun _=> false)))*encodingMatrix n d=
      (V:Op (Bits W))*aa (gL k rd rk a yF):=by
    rw [Zad,hE]
    rfl
  have aas (X:Op (Word n d)):circuitChannel C (encode n d X)=
      e9 V (gL k rd rk a yF) output X:=by
    have hm:((V:Op (Bits W))*aa (aJ input (fun _=> false)))*encode n d X*
        ((V:Op (Bits W))*aa (aJ input (fun _=> false)))ᴴ=
        (((V:Op (Bits W))*aa (aJ input (fun _=> false)))*encodingMatrix n d)*X*
          (((V:Op (Bits W))*aa (aJ input (fun _=> false)))*encodingMatrix n d)ᴴ:=by
      simp only [encode,ZaN,Zad]
    rw [hM] at hm
    exact (hC (encode n d X)).trans ((congrArg (fun Z:Op (Bits W)=> discard (aL output) Z) hm).trans
      (wM V (gL k rd rk a yF) output X).symm)
  have H:=Ji (gL k rd rk a yF) output
    (m_ n k rd rk a hn) V a he
  refine (le_of_eq ?_).trans H
  apply congrArg (fun f:Op (Word n d) → Op (Bits (inputQubits n k))=> diamond f)
  funext X
  exact congrArg₂ (fun A B:Op (Bits (inputQubits n k))=> A-B)
    ((aas X).trans (wM V (gL k rd rk a yF) output X))
    (wM (m_ n k rd rk a hn) (gL k rd rk a yF) output X)
end
end RandomDimReduction.Channel
section
open Matrix MeasureTheory RandomDimReduction.Channel
open scoped ComplexConjugate ENNReal
attribute [local instance] Classical.propDecidable Classical.decEq
theorem solution:
    ∃ (c:ℝ) (K:ℕ),0 < c ∧
      ∀ n k d:ℕ,0 < n → 1 ≤ k → k ≤ d →
      ∀ eps:ℝ,0 < eps → eps < 1 →
        ∃ C:Circuit (inputQubits n d) (inputQubits n k),
          (circuitSize C:ℝ) ≤ polyBound c K n d eps ∧
          diamond (fun X:Op (Word n d)=>
            circuitChannel C (encode n d X) - encode n k (RTP n k d X)) ≤
              ZaX eps:=by
  obtain ⟨c₀,K,abD⟩:=Ec
  refine ⟨((c₀:ℝ)+1)*implementationResourceScale^K,K,Ea c₀ K,?_⟩
  intro n k d hn hk hkd eps aaE hunit
  let rd:=bF n d
  let rk:=bF n k
  let a:=jZ eps
  have hrd:0 < rd:=CO hn (hk.trans hkd)
  have hrk:0 < rk:=CO hn hk
  have yF:d ≤ 2^rd:=by
    have H:=BW n d
    change d+n < 2^rd at H
    omega
  have Zt:k+n < 2^rk:=BW n k
  have aau:qubits d ≤ rd:=zt n d
  have Zw:qubits k ≤ rk:=zt n k
  have yJ:∀ i,ch (b5 n k i) ≤ rk:=
    implementationChoice_rejectionWidth hk
  obtain ⟨C,yu,aa1⟩:=Fh hn hk (hk.trans hkd) hrd hrk a yF aau Zw yJ
  refine ⟨C,?_,?_⟩
  · have hs:=yu.trans (abD n k d a hk)
    calc
      (circuitSize C:ℝ) ≤ (c₀:ℝ)*((n+rd+rk+a+2:ℕ):ℝ)^K:=by exact_mod_cast hs
      _ ≤ polyBound (((c₀:ℝ)+1)*implementationResourceScale^K) K n d eps:=
        implementationPolynomial_bound (hk.trans hkd) hkd aaE hunit.le
  · have hsample:=Eb hn hk hkd a yF Zt Zw yJ
    let F:=fun X:Op (Word n d)=> circuitChannel C (encode n d X)-
      gm k rd rk a hn yF Zw X
    let G:=fun X:Op (Word n d)=> gm k rd rk a hn yF Zw X-
      encode n k (RTP n k d X)
    have he:(fun X:Op (Word n d)=> circuitChannel C (encode n d X)-encode n k (RTP n k d X))=
        (fun X=> F X+G X):=by
      funext X
      dsimp only [F,G]
      abel
    rw [he]
    calc
      diamond (fun X=> F X+G X) ≤ diamond F+diamond G:=ZK F G
      _ ≤ ZaX (((2:ℝ)^a)⁻¹)+ZaX (((2:ℝ)^a)⁻¹):=
        add_le_add aa1 hsample
      _=ZaX (2*((2:ℝ)^a)⁻¹):=by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
      _ ≤ ZaX eps:=ZcP (Xa aaE)
end
end
